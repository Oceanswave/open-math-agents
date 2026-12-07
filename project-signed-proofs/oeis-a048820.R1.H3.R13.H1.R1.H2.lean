import OMAReductions.R_oeis_a048820_R1_H3_R13_H1_R1
/-! An interval that survives every subdivision must pass one numerical test. For denominators b,d and endpoint offsets L,H put m=min(b−2L,d−2H), g=d−2H−(b−2L). The test requires m>0 and min(b,d)≤2^(⌊m/|g|⌋+1)m. When it fails, the outer children on the discarded side are excluded until the inward child is also excluded. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.Bisection
abbrev Registers := ℤ×ℤ×ℤ×ℤ
def midpoint (v:Registers):ℤ:= 2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def left (v:Registers):Registers:=(v.1,v.1+v.2.1,2*v.2.2.1,-midpoint v)
def right (v:Registers):Registers:=(v.1+v.2.1,v.2.1,midpoint v,2*v.2.2.2)
def next (v:Registers) := if midpoint v ≤ 0 then left v else right v
def other (v:Registers) := if midpoint v ≤ 0 then right v else left v
def start:Registers:=(1237,697,607,302)
def registers:ℕ→Registers := Nat.rec start (fun _ v=>next v)
def possible (v:Registers):Prop:=v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1
instance (v:Registers):Decidable (possible v):=by unfold possible;infer_instance

theorem fork_iff (v:Registers) (pos:0 ≤ v.1+v.2.1) : possible (other v) ↔
    2*v.2.2.1 ≤ v.1 ∧ 2*v.2.2.2 ≤ v.2.1 :=by
  rcases v with ⟨b,d,l,h⟩
  change 0 ≤ b+d at pos
  unfold other midpoint
  split <;> rename_i which
  · change (2*l-2*h+d-b ≤ b+d ∧ 2*h ≤ d) ↔ 2*l ≤ b ∧ 2*h ≤ d
    dsimp only at which
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> omega
  · change (2*l ≤ b ∧ -(2*l-2*h+d-b) ≤ b+d) ↔ 2*l ≤ b ∧ 2*h ≤ d
    dsimp only at which
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> omega
def extinct : ℕ→Registers→Bool := Nat.rec (fun v=> !decide (possible v))
  (fun _ prev v=> !decide (possible v) || (prev (left v) && prev (right v)))

@[simp] theorem extinct_zero (v:Registers):extinct 0 v= !decide (possible v):=rfl
@[simp] theorem extinct_succ (t:ℕ) (v:Registers):extinct (t+1) v=(!decide (possible v) || (extinct t (left v) && extinct t (right v))):=rfl

end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection

def persistent (v:Registers) := ∀ t:ℕ,extinct t v=false

private theorem forever_possible {v:Registers} (h:persistent v):possible v:=by
  by_contra no
  have z:=h 0
  simp [no] at z

private theorem never_of_failed {v:Registers} (no:¬possible v) (t:ℕ):extinct t v=true:=by
  cases t <;> simp [no]

private theorem keep_right {v:Registers} (h:persistent v) (no:¬possible (left v)):
    persistent (right v):=by
  intro t
  have z:=h (t+1)
  simp only [extinct_succ,never_of_failed no t,Bool.true_and,Bool.or_eq_false_iff] at z
  exact z.2

private def mirror (v:Registers):Registers:=(v.2.1,v.1,v.2.2.2,v.2.2.1)
private theorem flip_left (v:Registers):mirror (left v)=right (mirror v):=by
  rcases v with ⟨b,d,l,h⟩
  simp only [mirror,left,right,midpoint,Prod.mk.injEq]
  exact ⟨by ring,trivial,by ring,trivial⟩
private theorem flip_right (v:Registers):mirror (right v)=left (mirror v):=by
  rcases v with ⟨b,d,l,h⟩
  simp only [mirror,left,right,midpoint,Prod.mk.injEq]
  exact ⟨trivial,by ring,trivial,by ring⟩

private theorem flip_persistent {v:Registers} (h:persistent v):persistent (mirror v):=by
  have ok (v:Registers):possible (mirror v) ↔ possible v:=And.comm
  have stable (t:ℕ) (v:Registers):extinct t (mirror v)=extinct t v:=by
    induction t generalizing v with
    | zero=>simp [ok]
    | succ t ih=>
      simp only [extinct_succ,ok,←flip_left,←flip_right,ih]
      rw [Bool.and_comm]
  intro t;rw [stable];exact h t

-- The inward children on one side of a dyadic midpoint.
private def fan (b w m g:ℤ) (i:ℕ):Registers:=
  (b+i*w,w,b+i*w+(2:ℤ)^i*((i:ℤ)*g-m),-(2:ℤ)^i*g)

private theorem fan_succ (b w m g:ℤ) (i:ℕ):fan b w m g (i+1)=right (fan b w m g i):=by
  simp only [fan,right,midpoint,Nat.cast_add,Nat.cast_one,pow_succ,Prod.mk.injEq]
  exact ⟨by ring,trivial,by ring,by ring⟩

private theorem fan_gap (b w m g:ℤ) (k:ℕ) (W:0 ≤ w) (M:0 ≤ m) (G:0 ≤ g)
    (thin:(2:ℤ)^k*m < b) (h:persistent (fan b w m g 0)) : (k:ℤ)*g ≤ m:=by
  have all (i:ℕ) (le:i ≤ k):persistent (fan b w m g i):=by
    induction i with
    | zero=>exact h
    | succ i ih=>
      rw [fan_succ]
      apply keep_right (ih (by omega))
      intro ok
      have cond:=ok.1
      change 2*(b+(i:ℤ)*w+(2:ℤ)^i*((i:ℤ)*g-m)) ≤ b+(i:ℤ)*w at cond
      have lim:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) le) M
      rw [pow_succ] at lim
      nlinarith only [cond,lim,thin,mul_nonneg (Nat.cast_nonneg i) W,
        mul_nonneg (pow_nonneg (by norm_num : (0:ℤ) ≤ 2) i) (mul_nonneg (Nat.cast_nonneg i) G)]
  have val:=(forever_possible (all k le_rfl)).1
  change b+(k:ℤ)*w+(2:ℤ)^k*((k:ℤ)*g-m) ≤ b+(k:ℤ)*w at val
  have zero:(2:ℤ)^k*((k:ℤ)*g-m) ≤ 0:=by linarith only [val]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right zero (by positivity))

private theorem left_gap (b d l h:ℤ) (k:ℕ) (w:0 ≤ b+d)
    (g:0 ≤ midpoint (b,d,l,h)) (m:0 ≤ b-2*l) (thin:(2:ℤ)^k*(b-2*l) < b)
    (keep:persistent (left (b,d,l,h))) : (k:ℤ)*midpoint (b,d,l,h) ≤ b-2*l:=by
  apply fan_gap b (b+d) (b-2*l) (midpoint (b,d,l,h)) k w m g thin
  convert keep using 1 <;> simp [fan,left]

theorem sibling_gap (s:Registers) (k:ℕ) (bp:0 ≤ s.1) (dp:0 ≤ s.2.1)
    (keep:persistent (other s))
    (thin:(2:ℤ)^k*min (s.1-2*s.2.2.1) (s.2.1-2*s.2.2.2) < min s.1 s.2.1):
    (k:ℤ)*|midpoint s| ≤ min (s.1-2*s.2.2.1) (s.2.1-2*s.2.2.2):=by
  rcases s with ⟨b,d,l,h⟩
  change 0 ≤ b at bp
  change 0 ≤ d at dp
  change (2:ℤ)^k*min (b-2*l) (d-2*h) < min b d at thin
  change (k:ℤ)*|midpoint (b,d,l,h)| ≤ min (b-2*l) (d-2*h)
  obtain ⟨ml,mh⟩:=(fork_iff _ (by change 0 ≤ b+d;omega)).mp (forever_possible keep)
  change 2*l ≤ b at ml
  change 2*h ≤ d at mh
  by_cases dir:midpoint (b,d,l,h) ≤ 0
  · have cmp:d-2*h ≤ b-2*l:=by unfold midpoint at dir;dsimp only at dir;omega
    rw [min_eq_right cmp] at thin ⊢
    rw [abs_of_nonpos dir]
    have rev:midpoint (d,b,h,l)= -midpoint (b,d,l,h):=by unfold midpoint;dsimp;ring
    rw [←rev]
    apply left_gap d b h l k (by omega) (by rw [rev];omega) (by omega) (thin.trans_le (min_le_right _ _))
    have pp:=flip_persistent keep
    rw [other,if_pos dir,flip_right] at pp
    exact pp
  · have cmp:b-2*l ≤ d-2*h:=by unfold midpoint at dir;dsimp only at dir;omega
    rw [min_eq_left cmp] at thin ⊢
    rw [abs_of_nonneg (by omega : 0 ≤ midpoint (b,d,l,h))]
    apply left_gap b d l h k (by omega) (by omega) (by omega) (thin.trans_le (min_le_left _ _))
    simpa only [other,if_neg dir] using keep
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection

def area (s:Registers):ℤ:=s.1*s.2.1-s.1*s.2.2.2-s.2.1*s.2.2.1
theorem area_next (s:Registers):area (next s)=2*area s:=by
  rcases s with ⟨b,d,l,h⟩
  unfold next;split <;> dsimp [area,left,right,midpoint] <;> ring
theorem area_along_path (n:ℕ):area (registers n)=(2:ℤ)^(16+n):=by
  induction n with
  | zero=>decide
  | succ n ih=>change area (next (registers n))=_;rw [area_next,ih,←Nat.add_assoc,pow_succ];ring

theorem den_positive (n:ℕ):0 < (registers n).1 ∧ 0 < (registers n).2.1:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change 0 < (next (registers n)).1 ∧ 0 < (next (registers n)).2.1
    unfold next
    split <;> dsimp only [left,right] <;> omega

def weightU (s:Registers):ℤ:=s.2.1-2*s.2.2.2
def weightV (s:Registers):ℤ:=s.1-2*s.2.2.1
def margin (s:Registers):ℤ:=min (weightV s) (weightU s)

theorem weights_exact (n:ℕ) : let s:=registers n
    s.1*weightU s+s.2.1*weightV s=(2:ℤ)^(17+n):=by
  let s:=registers n
  have ar:=area_along_path n
  change area s=_ at ar
  change s.1*weightU s+s.2.1*weightV s=_
  rw [show 17+n=(16+n)+1 by omega,pow_succ,←ar]
  dsimp only [area,weightU,weightV];ring

theorem mediant_bound (n k:ℕ) (keep:persistent (other (registers n)))
    (thin:(2:ℤ)^k*margin (registers n) < min (registers n).1 (registers n).2.1):
    (k:ℤ)*((registers n).1+(registers n).2.1)*|midpoint (registers n)| ≤ (2:ℤ)^(17+n):=by
  let s:=registers n
  obtain ⟨bp,dp⟩:=den_positive n
  have gap:=sibling_gap s k bp.le dp.le keep thin
  have minB:margin s ≤ weightU s:=min_le_right _ _
  have minD:margin s ≤ weightV s:=min_le_left _ _
  have bound:(k:ℤ)*|midpoint s| ≤ margin s:=gap
  have one:=mul_le_mul_of_nonneg_left (bound.trans minB) bp.le
  have two:=mul_le_mul_of_nonneg_left (bound.trans minD) dp.le
  have tot:s.1*weightU s+s.2.1*weightV s=(2:ℤ)^(17+n):=weights_exact n
  change (k:ℤ)*(s.1+s.2.1)*|midpoint s| ≤ _
  nlinarith only [one,two,tot]
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection

private theorem parity (n:ℕ): (registers n).1%2=1 ∨ (registers n).2.1%2=1:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change (next (registers n)).1%2=1 ∨ (next (registers n)).2.1%2=1
    unfold next;split <;> dsimp [left,right] <;> omega

private theorem smaller (n:ℕ): (registers n).1 < (2:ℤ)^(16+n) ∧ (registers n).2.1 < (2:ℤ)^(16+n):=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change (next (registers n)).1 < (2:ℤ)^(16+(n+1)) ∧ (next (registers n)).2.1 < (2:ℤ)^(16+(n+1))
    rw [←Nat.add_assoc,pow_succ]
    have pp:0 < (2:ℤ)^(16+n):=by positivity
    unfold next;split <;> dsimp only [left,right] <;> omega

theorem strict_midpoint (n:ℕ):midpoint (registers n)≠0:=by
  let s:=registers n
  intro equal
  have eq:weightU s=weightV s:=by
    change midpoint s=0 at equal
    dsimp only [weightU,weightV,midpoint] at equal ⊢
    omega
  have prod:(s.1+s.2.1)*weightU s=(2:ℤ)^(17+n):=by
    have all:=weights_exact n
    change s.1*weightU s+s.2.1*weightV s=_ at all
    rw [←eq] at all
    nlinarith only [all]
  obtain ⟨bp,dp⟩:=den_positive n
  have wpos:0 < s.1+s.2.1:=add_pos bp dp
  have pp:0 < (2:ℤ)^(17+n):=by positivity
  have up:0 < weightU s:=pos_of_mul_pos_right (prod.trans_gt pp) wpos.le
  have natprod:(s.1+s.2.1).toNat*(weightU s).toNat=2^(17+n):=by
    exact_mod_cast (show (((s.1+s.2.1).toNat:ℕ):ℤ)*(((weightU s).toNat:ℕ):ℤ)=(2:ℤ)^(17+n) by simpa [Int.toNat_of_nonneg wpos.le,Int.toNat_of_nonneg up.le] using prod)
  have par:(weightU s).toNat%2=1:=by
    have one:=parity n
    change s.1%2=1 ∨ s.2.1%2=1 at one
    dsimp only [weightU,weightV] at eq ⊢
    dsimp only [weightU] at up
    omega
  have div:(weightU s).toNat∣2^(17+n):=natprod ▸ dvd_mul_left .. 
  obtain ⟨k,_,power⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp div
  have one:weightU s=1:=by
    cases k with
    | zero=>simp only [pow_zero] at power;omega
    | succ k=>rw [pow_succ] at power;omega
  rw [one,mul_one,show 17+n=(16+n)+1 by omega,pow_succ] at prod
  obtain ⟨x,y⟩:=smaller n
  change s.1 < (2:ℤ)^(16+n) at x
  change s.2.1 < (2:ℤ)^(16+n) at y
  omega

def lifeTest (s:Registers):ℕ:=(margin s/|midpoint s|).toNat+1

theorem persistent_test (n:ℕ) (keep:persistent (other (registers n))) :
    0 < margin (registers n) ∧ min (registers n).1 (registers n).2.1 ≤
      (2:ℤ)^(lifeTest (registers n))*margin (registers n):=by
  let s:=registers n
  obtain ⟨bp,dp⟩:=den_positive n
  have delta:0 < |midpoint s|:=abs_pos.mpr (strict_midpoint n)
  have can:possible (other s):=by
    have z:=keep 0
    simpa using z
  obtain ⟨ll,rr⟩:=(fork_iff s (add_nonneg bp.le dp.le)).mp can
  have m:0 ≤ margin s:=le_min (sub_nonneg.mpr ll) (sub_nonneg.mpr rr)
  have L:(margin s/|midpoint s|).toNat=(margin s/|midpoint s|:ℤ):=Int.toNat_of_nonneg (Int.ediv_nonneg m delta.le)
  have bound:margin s < (lifeTest s:ℤ)*|midpoint s|:=by
    have z:=Int.emod_add_mul_ediv (margin s) |midpoint s|
    have r:=Int.emod_lt_of_pos (margin s) delta
    dsimp [lifeTest]
    rw [L,add_mul,one_mul,mul_comm (margin s/|midpoint s|)]
    omega
  have ret:min s.1 s.2.1 ≤ (2:ℤ)^lifeTest s*margin s:=by
    by_contra! bad
    exact (not_lt_of_ge (sibling_gap s (lifeTest s) bp.le dp.le keep bad)) bound
  change 0 < margin s ∧ _
  refine ⟨?_,ret⟩
  by_contra! no
  have z:margin s=0:=by omega
  rw [z,mul_zero] at ret
  exact (not_lt_of_ge ret) (lt_min bp dp)
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection
theorem single_test_witness : OMA.R_oeis_a048820_R1_H3_R13_H1_R1.H2:=by
  change ∀ n:ℕ,4096 ≤ n → (¬∃ t:ℕ,extinct t (other (registers n))=true) →
    0 < margin (registers n) ∧ min (registers n).1 (registers n).2.1 ≤ (2:ℤ)^lifeTest (registers n)*margin (registers n)
  intro n _ none
  apply persistent_test
  intro t
  cases eq:extinct t (other (registers n)) with
  | false=>rfl
  | true=>exact (none ⟨t,eq⟩).elim
end MinkowskiSeparation.Bisection
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R13_H1_R1.H2:=MinkowskiSeparation.Bisection.single_test_witness

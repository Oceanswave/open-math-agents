import OMAReductions.R_oeis_a048820_R1_H3_R13_H1_R1_H1_R1
/-! A surviving discarded interval must enter one of the ten outward children. Credit: @Oceanswave. -/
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
def extinct : ℕ→Registers→Bool := Nat.rec (fun v=> !decide (possible v))
  (fun _ prev v=> !decide (possible v) || (prev (left v) && prev (right v)))

@[simp] theorem extinct_zero (v:Registers):extinct 0 v= !decide (possible v):=rfl
@[simp] theorem extinct_succ (t:ℕ) (v:Registers):extinct (t+1) v=(!decide (possible v) || (extinct t (left v) && extinct t (right v))):=rfl
def persistent (s:Registers):Prop:=∀ d:ℕ,extinct d s=false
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
theorem parity (n:ℕ): (registers n).1%2=1 ∨ (registers n).2.1%2=1:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change (next (registers n)).1%2=1 ∨ (next (registers n)).2.1%2=1
    unfold next;split <;> dsimp [left,right] <;> omega

theorem smaller (n:ℕ): (registers n).1 < (2:ℤ)^(16+n) ∧ (registers n).2.1 < (2:ℤ)^(16+n):=by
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

end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Bisection.FiniteFan
open MinkowskiSeparation.Bisection
theorem failed {v:Registers} (no:¬possible v) (t:ℕ):extinct t v=true:=by
  cases t <;> simp [no]
theorem possible_of_alive {v:Registers} {t:ℕ} (keep:extinct t v=false):possible v:=by
  by_contra no
  rw [failed no] at keep
  contradiction
def mirror (v:Registers):Registers:=(v.2.1,v.1,v.2.2.2,v.2.2.1)
theorem flip_left (v:Registers):mirror (left v)=right (mirror v):=by
  rcases v with ⟨b,d,l,h⟩
  simp only [mirror,left,right,midpoint,Prod.mk.injEq]
  exact ⟨by ring,trivial,by ring,trivial⟩
theorem flip_right (v:Registers):mirror (right v)=left (mirror v):=by
  rcases v with ⟨b,d,l,h⟩
  simp only [mirror,left,right,midpoint,Prod.mk.injEq]
  exact ⟨trivial,by ring,trivial,by ring⟩

theorem mirror_dead (n:ℕ) (s:Registers):extinct n (mirror s)=extinct n s:=by
  have ok (v:Registers):possible (mirror v) ↔ possible v:=And.comm
  have stable (t:ℕ) (v:Registers):extinct t (mirror v)=extinct t v:=by
    induction t generalizing v with
    | zero=>simp [ok]
    | succ t ih=>
      simp only [extinct_succ,ok,←flip_left,←flip_right,ih]
      rw [Bool.and_comm]
  exact stable n s
def fan (b w m g:ℤ) (i:ℕ):Registers:=
  (b+i*w,w,b+i*w+(2:ℤ)^i*((i:ℤ)*g-m),-(2:ℤ)^i*g)

theorem fan_succ (b w m g:ℤ) (i:ℕ):fan b w m g (i+1)=right (fan b w m g i):=by
  simp only [fan,right,midpoint,Nat.cast_add,Nat.cast_one,pow_succ,Prod.mk.injEq]
  exact ⟨by ring,trivial,by ring,by ring⟩

end MinkowskiSeparation.Bisection.FiniteFan
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection
def edgeClear (e w m g:ℤ) (k:ℕ):Prop:=∀ i:ℕ,i < k →
    (2:ℤ)^(i+1)*(m-(i:ℤ)*g) < e+(i:ℤ)*w

theorem clear_fan (e w m g:ℤ) (k:ℕ) (past:m < (k:ℤ)*g) (narrow:edgeClear e w m g k):
    extinct k (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g 0)=true:=by
  by_contra! no
  have root:extinct k (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g 0)=false:=by cases h:extinct k (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g 0) <;> simp_all
  have all (i:ℕ) (le:i ≤ k):extinct (k-i) (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g i)=false:=by
    induction i with
    | zero=>simpa using root
    | succ i ih=>
      rw [MinkowskiSeparation.Bisection.FiniteFan.fan_succ]
      have edge:=narrow i (by omega)
      have absent:¬possible (left (MinkowskiSeparation.Bisection.FiniteFan.fan e w m g i)):=by
        intro ok
        have cond:=ok.1
        change 2*(e+(i:ℤ)*w+(2:ℤ)^i*((i:ℤ)*g-m)) ≤ e+(i:ℤ)*w at cond
        rw [pow_succ] at edge
        nlinarith only [edge,cond]
      have prev:=ih (by omega : i ≤ k)
      rw [show k-i=(k-(i+1))+1 by omega,extinct_succ,MinkowskiSeparation.Bisection.FiniteFan.failed absent,Bool.true_and] at prev
      exact (Bool.or_eq_false_iff.mp prev).2
  have z:=all k le_rfl
  simp only [Nat.sub_self,extinct_zero,Bool.not_eq_false',decide_eq_true_eq] at z
  have val:=z.1
  change e+(k:ℤ)*w+(2:ℤ)^k*((k:ℤ)*g-m) ≤ e+(k:ℤ)*w at val
  have pos:=mul_pos (show (0:ℤ) < 2^k by positivity) (sub_pos.mpr past)
  linarith only [val,pos]

def outerDen (s:Registers):ℤ:=if midpoint s ≤ 0 then s.2.1 else s.1

theorem clear_sibling (s:Registers) (k:ℕ) (past:margin s < (k:ℤ)*|midpoint s|)
    (narrow:edgeClear (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| k):
    extinct k (other s)=true:=by
  rcases s with ⟨b,d,l,h⟩
  let g:=midpoint (b,d,l,h)
  by_cases hdir:g ≤ 0
  · have cmp:d-2*h ≤ b-2*l:=by dsimp [g,midpoint] at hdir;omega
    have mg:margin (b,d,l,h)=d-2*h:=min_eq_right cmp
    have rev:midpoint (d,b,h,l)= -g:=by unfold midpoint;dsimp only [g,midpoint];ring
    rw [mg,abs_of_nonpos hdir] at past narrow
    have e:outerDen (b,d,l,h)=d:=if_pos hdir
    rw [e] at narrow
    have proven:=clear_fan d (b+d) (d-2*h) (-g) k past narrow
    rw [other,if_pos hdir,←MinkowskiSeparation.Bisection.FiniteFan.mirror_dead,MinkowskiSeparation.Bisection.FiniteFan.flip_right]
    change extinct k (left (d,b,h,l))=true
    convert proven using 1 <;> simp [MinkowskiSeparation.Bisection.FiniteFan.fan,left,rev,add_comm]
  · have cmp:b-2*l ≤ d-2*h:=by dsimp [g,midpoint] at hdir;omega
    have mg:margin (b,d,l,h)=b-2*l:=min_eq_left cmp
    rw [mg,abs_of_nonneg (le_of_not_ge hdir)] at past narrow
    have e:outerDen (b,d,l,h)=b:=if_neg hdir
    rw [e] at narrow
    have proven:=clear_fan b (b+d) (b-2*l) g k past narrow
    rw [other,if_neg hdir]
    convert proven using 1 <;> simp [MinkowskiSeparation.Bisection.FiniteFan.fan,left,g]
def hitAt (c e w m g:ℤ) (i:ℕ):Prop:=e+(i:ℤ)*w ≤ c*(2:ℤ)^i*(m-(i:ℤ)*g)
def nearEnd (t i:ℕ):Prop:=i ≤ 1 ∨ t ≤ i+3

theorem hit_next {c e w m g:ℤ} {i:ℕ} (cp:0 ≤ c) (ep:0 ≤ e) (wp:0 ≤ w)
    (early:2 ≤ i) (room:((i:ℤ)+4)*g ≤ m) (hit:hitAt c e w m g i):
    hitAt c e w m g (i+1):=by
  let P:=c*2^i
  let u:=m-(i:ℤ)*g
  let D:=e+(i:ℤ)*w
  have pn:0 ≤ P:=mul_nonneg cp (by positivity)
  have enough:2*w ≤ D:=by
    have h:=mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ i by exact_mod_cast early) wp
    dsimp only [D];linarith only [h,ep]
  have grow:3*u ≤ 4*(u-g):=by dsimp only [u];nlinarith only [room]
  have more:=mul_le_mul_of_nonneg_left grow pn
  change D ≤ P*u at hit
  have bound:D+w ≤ 2*P*(u-g):=by nlinarith only [more,hit,enough]
  unfold hitAt
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  dsimp only [D,P,u] at bound
  nlinarith only [bound]

theorem maximal_probe {c e w m g:ℤ} {i t:ℕ} (cp:0 ≤ c) (ep:0 ≤ e) (wp:0 ≤ w)
    (gp:0 ≤ g) (fits:(t:ℤ)*g ≤ m) (it:i ≤ t) (hit:hitAt c e w m g i):
    ∃ j:ℕ,i ≤ j ∧ j ≤ t ∧ nearEnd t j ∧ hitAt c e w m g j:=by
  by_cases near:nearEnd t i
  · exact ⟨i,le_rfl,it,near,hit⟩
  · have far:1 < i ∧ i+3 < t:=by unfold nearEnd at near;omega
    have induction_ (k:ℕ) (lo:i ≤ k) (hi:k ≤ t-3):hitAt c e w m g k:=by
      induction k,lo using Nat.le_induction with
      | base=>exact hit
      | succ k bound ih=>
        apply hit_next cp ep wp (by omega) _ (ih (by omega))
        apply le_trans _ fits
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k+4 ≤ t)) gp
    exact ⟨t-3,by omega,by omega,Or.inr (by omega),induction_ _ (by omega) le_rfl⟩

theorem six_clear {e w m g:ℤ} {t:ℕ} (ep:0 ≤ e) (wp:0 ≤ w) (gp:0 ≤ g)
    (fits:(t:ℤ)*g ≤ m)
    (clear:∀ j:ℕ,j ≤ t → nearEnd t j → ¬hitAt 2 e w m g j):
    edgeClear e w m g (t+1):=by
  intro i small
  by_contra! high
  have hit:hitAt 2 e w m g i:=by simpa only [hitAt,pow_succ,mul_comm ((2:ℤ)^i) 2] using high
  obtain ⟨j,_,jt,near,h⟩:=maximal_probe (by decide : (0:ℤ) ≤ 2) ep wp gp fits (by omega : i ≤ t) hit
  exact clear j jt near h
def lastProbe (s:Registers):ℕ:=(margin s/|midpoint s|).toNat
def probeList (t:ℕ):List ℕ:=[0,1,t-3,t-2,t-1,t]
instance (c e w m g:ℤ) (j:ℕ):Decidable (hitAt c e w m g j):=by unfold hitAt;infer_instance

def probeFlag (c:ℤ) (positiveOnly:Bool) (s:Registers):Bool:=
  (probeList (lastProbe s)).any (fun j=>decide (j ≤ lastProbe s ∧ (positiveOnly=true → 0 < j) ∧
    hitAt c (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| j))

theorem mem_probes {j t:ℕ} (le:j ≤ t) (near:nearEnd t j):j∈probeList t:=by
  simp only [probeList,List.mem_cons,List.not_mem_nil,or_false]
  unfold nearEnd at near
  omega

theorem quot_bounds (s:Registers) (mp:0 ≤ margin s) (gp:0 < |midpoint s|):
    (lastProbe s:ℤ)*|midpoint s| ≤ margin s ∧ margin s < ((lastProbe s:ℤ)+1)*|midpoint s|:=by
  have cast:((lastProbe s:ℕ):ℤ)=margin s/|midpoint s|:=Int.toNat_of_nonneg (Int.ediv_nonneg mp gp.le)
  have e:=Int.emod_add_mul_ediv (margin s) |midpoint s|
  have lo:=Int.emod_nonneg (margin s) gp.ne'
  have hi:=Int.emod_lt_of_pos (margin s) gp
  rw [cast,add_mul,one_mul,mul_comm (margin s/|midpoint s|)]
  omega
theorem finite_clear_of_flag (n:ℕ) (mp:0 ≤ margin (registers n)) (no:probeFlag 2 false (registers n)=false):
    extinct (lastProbe (registers n)+1) (other (registers n))=true:=by
  let s:=registers n
  have gp:0 < |midpoint s|:=abs_pos.mpr (strict_midpoint n)
  obtain ⟨fits,stop⟩:=quot_bounds s mp gp
  have w:0 ≤ s.1+s.2.1:=add_nonneg (den_positive n).1.le (den_positive n).2.le
  have e:0 ≤ outerDen s:=by
    unfold outerDen;split <;> first | exact (den_positive n).2.le | exact (den_positive n).1.le
  apply clear_sibling s _ (by simpa only [Nat.cast_add,Nat.cast_one] using stop)
  apply six_clear e w gp.le fits
  intro j jt near hit
  have yes:probeFlag 2 false s=true:=List.any_eq_true.mpr
    ⟨j,mem_probes jt near,decide_eq_true ⟨jt,by simp,hit⟩⟩
  rw [no] at yes
  contradiction
theorem lift_child {s:Registers} (ok:possible s) (root:persistent (left s) ∨ persistent (right s)):persistent s:=by
  intro k;cases k with
  | zero=>simp [ok]
  | succ t=>rw [extinct_succ];rcases root with l|r <;> first | simp [ok,l t] | simp [ok,r t]
theorem extinct_later {s:Registers} {k:ℕ} (dead:extinct k s=true):extinct (k+1) s=true:=by
  induction k generalizing s with
  | zero=>
    by_cases ok:possible s
    · simp [ok] at dead
    · simp [ok]
  | succ k ih=>
    by_cases ok:possible s
    · simp only [extinct_succ,decide_eq_true ok,Bool.not_true,Bool.false_or,Bool.and_eq_true] at dead ⊢
      exact ⟨ih dead.1,ih dead.2⟩
    · simp [ok]

theorem later {s:Registers} {k t:ℕ} (le:k ≤ t) (dead:extinct k s=true):extinct t s=true:=by
  induction t,le using Nat.le_induction with
  | base=>exact dead
  | succ t le ih=>exact extinct_later ih

theorem some_child {s:Registers} (alive:persistent s):persistent (left s) ∨ persistent (right s):=by
  by_contra! neither
  obtain ⟨l,lo⟩:=not_forall.mp neither.1
  obtain ⟨r,ro⟩:=not_forall.mp neither.2
  have a:extinct l (left s)=true:=by cases h:extinct l (left s) <;> simp_all
  have b:extinct r (right s)=true:=by cases h:extinct r (right s) <;> simp_all
  have root:=alive (max l r+1)
  rw [extinct_succ,later (le_max_left l r) a,later (le_max_right l r) b] at root
  simp at root

theorem possible_of_persistent {s:Registers} (alive:persistent s):possible s:=by
  by_contra no;have v:=alive 0;simp [no] at v

theorem jump_three {e w m g:ℤ} {i:ℕ} (ep:0 ≤ e) (wp:0 ≤ w) (ib:2 ≤ i)
    (room:((i:ℤ)+8)*g ≤ m) (hit:hitAt 2 e w m g i):hitAt 1 e w m g (i+3):=by
  let u:=m-(i:ℤ)*g
  let D:=e+(i:ℤ)*w
  let P:ℤ:=2^i
  have pn:0 ≤ P:=by dsimp [P];positivity
  have enough:2*w ≤ D:=by
    dsimp only [D];linarith only [mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ i by exact_mod_cast ib) wp,ep]
  have mass:5*u ≤ 8*(u-3*g):=by dsimp only [u];nlinarith only [room]
  have gain:=mul_le_mul_of_nonneg_left mass pn
  change D ≤ 2*P*u at hit
  have bound:D+3*w ≤ (P*8)*(u-3*g):=by nlinarith only [hit,enough,gain]
  unfold hitAt;rw [one_mul,Nat.cast_add,Nat.cast_ofNat,pow_add];norm_num
  dsimp only [D,P,u] at bound
  nlinarith only [bound]

def fanState (e w m g:ℤ) (i:ℕ):Registers:=
  (e+i*w,w,e+i*w+(2:ℤ)^i*((i:ℤ)*g-m),-(2:ℤ)^i*g)
theorem fan_move (e w m g:ℤ) (i:ℕ):fanState e w m g (i+1)=right (fanState e w m g i):=
  MinkowskiSeparation.Bisection.FiniteFan.fan_succ ..

theorem persistent_fan_iff {e w m g:ℤ} {t:ℕ} (ep:0 < e) (wp:0 < w) (gp:0 ≤ g)
    (floor_:(t:ℤ)*g ≤ m) (stop:m < ((t:ℤ)+1)*g):
    persistent (fanState e w m g 0) ↔ ∃ i:ℕ,i ≤ t ∧ persistent (left (fanState e w m g i)):=by
  let F:=fanState e w m g
  have possible_ (i:ℕ) (it:i ≤ t):possible (F i):=by
    have room:((i:ℤ)*g-m) ≤ 0:=by
      have u:=mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ t by exact_mod_cast it) gp;omega
    constructor
    · change e+i*w+2^i*((i:ℤ)*g-m) ≤ e+i*w
      linarith only [mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 2^i by positivity) room]
    · change -(2:ℤ)^i*g ≤ w
      nlinarith only [mul_nonneg (show (0:ℤ) ≤ 2^i by positivity) gp,wp]
  constructor
  · intro start;by_contra! none
    have all (i:ℕ) (hi:i ≤ t+1):persistent (F i):=by
      induction i with
      | zero=>exact start
      | succ i ih=>
        rcases some_child (ih (by omega)) with l|r
        · exact (none i (by omega) l).elim
        · rw [show F (i+1)=right (F i) from fan_move ..];exact r
    have no:=(possible_of_persistent (all (t+1) le_rfl)).1
    change e+((t+1:ℕ):ℤ)*w+2^(t+1)*(((t+1:ℕ):ℤ)*g-m) ≤ e+((t+1:ℕ):ℤ)*w at no
    rw [Nat.cast_add,Nat.cast_one] at no
    have z:=mul_pos (show (0:ℤ) < 2^(t+1) by positivity) (sub_pos.mpr stop)
    linarith only [no,z]
  · rintro ⟨i,it,h⟩
    have back (j:ℕ) (jt:j ≤ t) (alive:persistent (F j)):persistent (F 0):=by
      induction j with
      | zero=>exact alive
      | succ j ih=>
        rw [show F (j+1)=right (F j) from fan_move ..] at alive
        exact ih (by omega) (MinkowskiSeparation.Bisection.FanDecision.lift_child (possible_ j (by omega)) (Or.inr alive))
    exact back i it (MinkowskiSeparation.Bisection.FanDecision.lift_child (possible_ i it) (Or.inl h))

theorem ten_branches {e w m g:ℤ} {t:ℕ} (ep:0 < e) (wp:0 < w) (gp:0 ≤ g)
    (fits:(t:ℤ)*g ≤ m) (stop:m < ((t:ℤ)+1)*g)
    (no:∀ j:ℕ,0 < j → j ≤ t → nearEnd t j → ¬hitAt 1 e w m g j):
    persistent (fanState e w m g 0) ↔
      ∃ i:ℕ,i ≤ t ∧ (i ≤ 1 ∨ t < i+8) ∧ persistent (left (fanState e w m g i)):=by
  rw [persistent_fan_iff ep wp gp fits stop]
  constructor
  · rintro ⟨i,it,p⟩
    refine ⟨i,it,?_,p⟩
    by_contra! far
    have edge:=(possible_of_persistent p).1
    change 2*(e+i*w+2^i*((i:ℤ)*g-m)) ≤ e+i*w at edge
    have hit:hitAt 2 e w m g i:=by unfold hitAt;nlinarith only [edge]
    have room:((i:ℤ)+8)*g ≤ m:=(mul_le_mul_of_nonneg_right (by exact_mod_cast far.2) gp).trans fits
    have red:=jump_three ep.le wp.le (by omega : 2 ≤ i) room hit
    obtain ⟨j,ij,jt,near,r⟩:=maximal_probe (by decide : (0:ℤ) ≤ 1) ep.le wp.le gp fits (by omega : i+3 ≤ t) red
    exact no j (by omega) jt near r
  · rintro ⟨i,it,_,p⟩;exact ⟨i,it,p⟩
def frame (s:Registers) (i:ℕ):Registers:=fanState (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| i
def branchList (t:ℕ):List ℕ:=[0,1,t-7,t-6,t-5,t-4,t-3,t-2,t-1,t]
def outerBranch (s:Registers) (i:ℕ):Registers:=left (frame s i)

theorem mem_ten {i t:ℕ} (le:i ≤ t) (near:i ≤ 1 ∨ t < i+8):i∈branchList t:=by
  simp only [branchList,List.mem_cons,List.not_mem_nil,or_false];omega
theorem near_of_mem {i t:ℕ} (h:i∈branchList t):i ≤ 1 ∨ t < i+8:=by
  simp only [branchList,List.mem_cons,List.not_mem_nil,or_false] at h;omega

theorem frame_zero (s:Registers):frame s 0=
    if midpoint s ≤ 0 then MinkowskiSeparation.Bisection.FiniteFan.mirror (other s) else other s:=by
  rcases s with ⟨b,d,l,h⟩
  by_cases side:midpoint (b,d,l,h) ≤ 0
  · have cmp:d-2*h ≤ b-2*l:=by dsimp [midpoint] at side;omega
    have mg:margin (b,d,l,h)=d-2*h:=min_eq_right cmp
    simp [frame,outerDen,side,other,fanState,mg,abs_of_nonpos side,
      MinkowskiSeparation.Bisection.FiniteFan.mirror,right]
  · have cmp:b-2*l ≤ d-2*h:=by dsimp [midpoint] at side;omega
    have mg:margin (b,d,l,h)=b-2*l:=min_eq_left cmp
    simp [frame,outerDen,side,other,fanState,mg,abs_of_nonneg (le_of_not_ge side),left]

theorem frame_equiv (s:Registers):persistent (other s) ↔ persistent (frame s 0):=by
  rw [frame_zero]
  split
  · simp only [persistent,MinkowskiSeparation.Bisection.FiniteFan.mirror_dead]
  · rfl

theorem ten_on_path (n:ℕ) (mp:0 ≤ margin (registers n)) (no:probeFlag 1 true (registers n)=false):
    persistent (other (registers n)) ↔ ∃ i:ℕ,i ≤ lastProbe (registers n) ∧
      i∈branchList (lastProbe (registers n)) ∧ persistent (outerBranch (registers n) i):=by
  let s:=registers n
  obtain ⟨b,d⟩:=den_positive n
  have ep:0 < outerDen s:=by unfold outerDen;split <;> first | exact b | exact d
  have gp:0 < |midpoint s|:=abs_pos.mpr (strict_midpoint n)
  have den:0 < s.1+s.2.1:=add_pos b d
  obtain ⟨fits,stop⟩:=MinkowskiSeparation.Bisection.FanDecision.quot_bounds s mp gp
  have reject (j:ℕ) (jp:0 < j) (jt:j ≤ lastProbe s) (near:nearEnd (lastProbe s) j):
      ¬hitAt 1 (outerDen s) (s.1+s.2.1) (margin s) |midpoint s| j:=by
    intro hit
    have yy:probeFlag 1 true s=true:=List.any_eq_true.mpr
      ⟨j,MinkowskiSeparation.Bisection.FanDecision.mem_probes jt near,decide_eq_true ⟨jt,fun _=>jp,hit⟩⟩
    rw [no] at yy;contradiction
  change persistent (other s) ↔ _
  rw [frame_equiv]
  change persistent (fanState (outerDen s) _ _ _ 0) ↔ _
  rw [ten_branches ep den gp.le fits stop reject]
  constructor
  · rintro ⟨i,it,near,live⟩;exact ⟨i,it,mem_ten it near,live⟩
  · rintro ⟨i,it,mem,live⟩;exact ⟨i,it,near_of_mem mem,live⟩

theorem eventual_iff (s:Registers):(∃ d:ℕ,extinct d s=true) ↔ ¬persistent s:=by
  constructor
  · rintro ⟨d,dead⟩ live;have z:=live d;rw [dead] at z;contradiction
  · intro h
    obtain ⟨d,not_⟩:=not_forall.mp h
    exact ⟨d,by cases b:extinct d s <;> simp_all⟩
theorem collapse_narrow_candidate : OMA.R_oeis_a048820_R1_H3_R13_H1_R1_H1_R1.H2:=by
  intro n
  change 0 < margin (registers n) →
    (probeFlag 1 true (registers n)=false ∧
      (probeFlag 2 false (registers n)=true →
      ∀ i:ℕ,i ≤ lastProbe (registers n) → i∈branchList (lastProbe (registers n)) →
        ∃ d:ℕ,extinct d (outerBranch (registers n) i)=true)) →
    ∃ d:ℕ,extinct d (other (registers n))=true
  rintro mp ⟨no,children_⟩
  cases flag:probeFlag 2 false (registers n) with
  | false=>exact ⟨_,finite_clear_of_flag n mp.le flag⟩
  | true=>
    apply (MinkowskiSeparation.Bisection.FanDecision.eventual_iff _).mpr
    intro live
    obtain ⟨i,it,mem,sub⟩:=(ten_on_path n mp.le no).mp live
    obtain ⟨d,dead⟩:=children_ flag i it mem
    have neg:=sub d
    rw [dead] at neg;contradiction

end MinkowskiSeparation.Bisection.FanDecision
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R13_H1_R1_H1_R1.H2:=MinkowskiSeparation.Bisection.FanDecision.collapse_narrow_candidate

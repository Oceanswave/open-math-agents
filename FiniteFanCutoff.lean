import SingleForkTest
namespace MinkowskiSeparation.Bisection.FiniteFan
open MinkowskiSeparation.Bisection
private theorem failed {v:Registers} (no:¬possible v) (t:ℕ):extinct t v=true:=by
  cases t <;> simp [no]
private theorem possible_of_alive {v:Registers} {t:ℕ} (keep:extinct t v=false):possible v:=by
  by_contra no
  rw [failed no] at keep
  contradiction
private def mirror (v:Registers):Registers:=(v.2.1,v.1,v.2.2.2,v.2.2.1)
private theorem flip_left (v:Registers):mirror (left v)=right (mirror v):=by
  rcases v with ⟨b,d,l,h⟩
  simp only [mirror,left,right,midpoint,Prod.mk.injEq]
  exact ⟨by ring,trivial,by ring,trivial⟩
private theorem flip_right (v:Registers):mirror (right v)=left (mirror v):=by
  rcases v with ⟨b,d,l,h⟩
  simp only [mirror,left,right,midpoint,Prod.mk.injEq]
  exact ⟨trivial,by ring,trivial,by ring⟩

private theorem mirror_dead (n:ℕ) (s:Registers):extinct n (mirror s)=extinct n s:=by
  have ok (v:Registers):possible (mirror v) ↔ possible v:=And.comm
  have stable (t:ℕ) (v:Registers):extinct t (mirror v)=extinct t v:=by
    induction t generalizing v with
    | zero=>simp [ok]
    | succ t ih=>
      simp only [extinct_succ,ok,←flip_left,←flip_right,ih]
      rw [Bool.and_comm]
  exact stable n s
private def fan (b w m g:ℤ) (i:ℕ):Registers:=
  (b+i*w,w,b+i*w+(2:ℤ)^i*((i:ℤ)*g-m),-(2:ℤ)^i*g)

private theorem fan_succ (b w m g:ℤ) (i:ℕ):fan b w m g (i+1)=right (fan b w m g i):=by
  simp only [fan,right,midpoint,Nat.cast_add,Nat.cast_one,pow_succ,Prod.mk.injEq]
  exact ⟨by ring,trivial,by ring,by ring⟩

private theorem fan_finite (b w m g:ℤ) (k:ℕ) (W:0 ≤ w) (M:0 ≤ m) (G:0 ≤ g)
    (thin:(2:ℤ)^k*m < b) (h:extinct k (fan b w m g 0)=false) : (k:ℤ)*g ≤ m:=by
  have all (i:ℕ) (le:i ≤ k):extinct (k-i) (fan b w m g i)=false:=by
    induction i with
    | zero=>simpa using h
    | succ i ih=>
      rw [fan_succ]
      have no:¬possible (left (fan b w m g i)):=by
        intro ok
        have cond:=ok.1
        change 2*(b+(i:ℤ)*w+(2:ℤ)^i*((i:ℤ)*g-m)) ≤ b+(i:ℤ)*w at cond
        have lim:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) le) M
        rw [pow_succ] at lim
        nlinarith only [cond,lim,thin,mul_nonneg (Nat.cast_nonneg i) W,
          mul_nonneg (pow_nonneg (by norm_num : (0:ℤ) ≤ 2) i) (mul_nonneg (Nat.cast_nonneg i) G)]
      have prior:=ih (by omega : i ≤ k)
      rw [show k-i=(k-(i+1))+1 by omega,extinct_succ,failed no, Bool.true_and] at prior
      exact (Bool.or_eq_false_iff.mp prior).2
  have z:=all k le_rfl
  simp only [Nat.sub_self,extinct_zero,Bool.not_eq_false',decide_eq_true_eq] at z
  have val:=z.1
  change b+(k:ℤ)*w+(2:ℤ)^k*((k:ℤ)*g-m) ≤ b+(k:ℤ)*w at val
  have zero:(2:ℤ)^k*((k:ℤ)*g-m) ≤ 0:=by linarith only [val]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right zero (by positivity))

private theorem left_finite (b d l h:ℤ) (k:ℕ) (w:0 ≤ b+d)
    (g:0 ≤ midpoint (b,d,l,h)) (m:0 ≤ b-2*l) (thin:(2:ℤ)^k*(b-2*l) < b)
    (keep:extinct k (left (b,d,l,h))=false) : (k:ℤ)*midpoint (b,d,l,h) ≤ b-2*l:=by
  apply fan_finite b (b+d) (b-2*l) (midpoint (b,d,l,h)) k w m g thin
  convert keep using 1 <;> simp [fan,left]

theorem finite_gap (s:Registers) (k:ℕ) (bp:0 ≤ s.1) (dp:0 ≤ s.2.1)
    (keep:extinct k (other s)=false)
    (thin:(2:ℤ)^k*min (s.1-2*s.2.2.1) (s.2.1-2*s.2.2.2) < min s.1 s.2.1):
    (k:ℤ)*|midpoint s| ≤ min (s.1-2*s.2.2.1) (s.2.1-2*s.2.2.2):=by
  rcases s with ⟨b,d,l,h⟩
  change 0 ≤ b at bp
  change 0 ≤ d at dp
  change (2:ℤ)^k*min (b-2*l) (d-2*h) < min b d at thin
  change (k:ℤ)*|midpoint (b,d,l,h)| ≤ min (b-2*l) (d-2*h)
  obtain ⟨ml,mh⟩:=(fork_iff _ (by change 0 ≤ b+d;omega)).mp (possible_of_alive keep)
  change 2*l ≤ b at ml
  change 2*h ≤ d at mh
  by_cases dir:midpoint (b,d,l,h) ≤ 0
  · have cmp:d-2*h ≤ b-2*l:=by unfold midpoint at dir;dsimp only at dir;omega
    rw [min_eq_right cmp] at thin ⊢
    rw [abs_of_nonpos dir]
    have rev:midpoint (d,b,h,l)= -midpoint (b,d,l,h):=by unfold midpoint;dsimp;ring
    rw [←rev]
    apply left_finite d b h l k (by omega) (by rw [rev];omega) (by omega) (thin.trans_le (min_le_right _ _))
    have pp:extinct k (mirror (other (b,d,l,h)))=false:=(mirror_dead k _).trans keep
    rw [other,if_pos dir,flip_right] at pp
    exact pp
  · have cmp:b-2*l ≤ d-2*h:=by unfold midpoint at dir;dsimp only at dir;omega
    rw [min_eq_left cmp] at thin ⊢
    rw [abs_of_nonneg (by omega : 0 ≤ midpoint (b,d,l,h))]
    apply left_finite b d l h k (by omega) (by omega) (by omega) (thin.trans_le (min_le_left _ _))
    simpa only [other,if_neg dir] using keep

theorem cutoff (n k:ℕ)
    (thin:(2:ℤ)^k*margin (registers n) < min (registers n).1 (registers n).2.1)
    (exceeds:margin (registers n) < (k:ℤ)*|midpoint (registers n)|):extinct k (other (registers n))=true:=by
  obtain ⟨bp,dp⟩:=den_positive n
  cases eq:extinct k (other (registers n)) with
  | true=>rfl
  | false=>exact (not_lt_of_ge (finite_gap _ k bp.le dp.le eq thin) exceeds).elim
#print axioms cutoff
end MinkowskiSeparation.Bisection.FiniteFan

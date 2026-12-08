import CriticalRunBounds
open private MinkowskiSeparation.Bisection.one_gap from FareyHeightSeparation
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection

theorem maxDen_grows {s:ℕ→Bool} (a t:ℕ):maxDen s (a+t)≤2^t*maxDen s a:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have step:=maxDen_run s (a+t) 1 (s (a+t)) (fun j hj=>by
      have eq:j=0:=by omega
      simp [eq])
    rw [←Nat.add_assoc,pow_succ]
    exact step.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))

theorem bounded_ratio {s:ℕ→Bool} {B:ℕ} (mix:∀ a:ℕ,Mixed s a (a+B)) (n:ℕ):
    maxDen s n≤2^B*height s n:=by
  by_cases nb:B≤n
  · let a:=n-B
    have eq:a+B=n:=Nat.sub_add_cancel nb
    have mx:=maxDen_grows (s:=s) a B
    have lo:=mixed_height (mix a)
    rw [eq] at mx lo
    exact mx.trans (Nat.mul_le_mul_left _ lo)
  · have mx:=maxDen_grows (s:=s) 0 n
    have one:height s 0=1:=rfl
    have lo:=height_mono s (Nat.zero_le n)
    rw [one] at lo
    simp only [Nat.zero_add,show maxDen s 0=1 by rfl,mul_one] at mx
    exact mx.trans ((Nat.pow_le_pow_right (by decide) (by omega : n≤B)).trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem first_high_pair {s:ℕ→Bool} {B q:ℕ} (mix:∀ a:ℕ,Mixed s a (a+B)) (qp:0<q):
    ∃ n:ℕ,q<height s n ∧ maxDen s n≤(2*2^B)*q:=by
  have grow:=sum_growth s 0 (2*q)
  simp only [Nat.zero_add,show height s 0=1 by rfl,show pair s 0=(1,1) by rfl,mul_one] at grow
  have high:=mixed_height (mix (2*q))
  have ex:∃ n:ℕ,q<height s n:=⟨2*q+B,by omega⟩
  let n:=Nat.find ex
  have yes:q<height s n:=Nat.find_spec ex
  have no (lt_:n-1<n):height s (n-1)≤q:=le_of_not_gt (Nat.find_min ex lt_)
  have nz:n≠0:=by intro z;rw [z,show height s 0=1 by rfl] at yes;omega
  have back:n-1+1=n:=by omega
  have cap:=maxDen_grows (s:=s) (n-1) 1
  rw [back] at cap
  exact ⟨n,yes,cap.trans ((Nat.mul_le_mul_left 2 ((bounded_ratio mix (n-1)).trans
    (Nat.mul_le_mul_left _ (no (by omega))))).trans_eq (by ring))⟩

theorem graph_gap_of_mixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (dom:x∈Icc (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) {B:ℕ} (mix:∀ a:ℕ,Mixed (bit (f x)) a (a+B))
    (p q:ℕ) (qp:0<q):1≤((2*2^B:ℕ):ℝ)*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  obtain ⟨n,high,cap⟩:=first_high_pair mix qp
  obtain ⟨sz,loc⟩:=located_address hf dom unit.1 nd n
  unfold height at high
  unfold maxDen at cap
  rw [pair_address unit.1 unit.2] at high cap
  have gap:=MinkowskiSeparation.Bisection.one_gap (p:=p) qp (oriented n _ sz) high (le_max_left _ _ |>.trans cap) (le_max_right _ _ |>.trans cap) loc
  push_cast at gap ⊢
  convert gap using 1 <;> ring

theorem badly_approximable_of_mixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {B:ℕ} (mix:∀ a:ℕ,Mixed (bit x) a (a+B))
    (p q:ℕ) (qp:0<q):1≤((2*2^B:ℕ):ℝ)*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  have xu:x<1:=by linarith [half.2]
  have nd:Nondyadic x:=fun t j=>Orbit.no_left_dyadic hf half fx t j
  exact graph_gap_of_mixed hf ⟨half.1.le,xu.le⟩ (by rw [fx];exact ⟨half.1.le,xu⟩) (by rwa [fx]) (by simpa only [fx] using mix) p q qp

#print axioms bounded_ratio
#print axioms first_high_pair
#print axioms badly_approximable_of_mixed
end MinkowskiSeparation.MixedGrowth


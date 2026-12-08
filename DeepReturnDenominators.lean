import DyadicParentDenominators
import RationalGapExponent5716233
open private MinkowskiSeparation.Jump.threshold from RationalGapExponent5716233
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth Jump

theorem interior_den (h i k t : ℕ) (lo : 2^k*i<t) (hi : t<2^k*(i+1)) :
    den h i+den h (i+1)≤den (h+k) t := by
  let r:=t-2^k*i
  have eq:t=2^k*i+r:=by dsimp[r];omega
  have low:0<r:=by dsimp[r];omega
  have high:r<2^k:=by dsimp[r];rw [Nat.mul_add,Nat.mul_one] at hi;omega
  change _≤(vertex (h+k) t).2
  rw [eq,interpolate h i k r high.le,coefficients_diatomic k r high.le]
  change (vertex h i).2+(vertex h (i+1)).2≤diatomic (2^k-r)*(vertex h i).2+diatomic r*(vertex h (i+1)).2
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (diatomic_positive _ (by omega))) (Nat.le_mul_of_pos_left _ (diatomic_positive _ low))

theorem input_address {n j h i : ℕ} (deep : h<n) (odd : j%2=1) (track : Track (mesh h i) ((j:ℝ)/2^n)) :
    2^(n-h)*i<j ∧ j<2^(n-h)*(i+1) := by
  let L:=2^(n-h)
  have e:(2:ℝ)^n=2^h*L:=by
    nth_rw 1 [show n=h+(n-h) by omega];rw [pow_add];norm_cast
  obtain ⟨_,_,l,r⟩:=track
  change (i:ℝ)≤(2^h:ℕ)*((j:ℝ)/2^n) at l
  change ((2^h:ℕ):ℝ)*((j:ℝ)/2^n)≤(i:ℝ)+1 at r
  push_cast at l r
  have val:(2:ℝ)^h*((j:ℝ)/2^n)=j/L:=by rw [e];field_simp
  rw [val] at l r
  have pos:0<(L:ℝ):=by dsimp[L];positivity
  have ll:i*L≤j:=by exact_mod_cast (le_div_iff₀ pos).mp l
  have rr:j≤(i+1)*L:=by exact_mod_cast (div_le_iff₀ pos).mp r
  have eL:L=2*2^(n-h-1):=by dsimp[L];nth_rw 1 [show n-h=(n-h-1)+1 by omega];rw [pow_succ,mul_comm]
  have ev (a:ℕ) : (L*a)%2=0:=by rw [eL,Nat.mul_assoc];omega
  rw [Nat.mul_comm i L] at ll
  rw [Nat.mul_comm (i+1) L] at rr
  have a:=ev i;have b:=ev (i+1)
  change L*i<j ∧ j<L*(i+1);omega

theorem expand_interior {L T i j P : ℕ} (large : 2≤T)
    (a : L*i<j) (b : j<L*(i+1)) (near_ : 2*rankDistance P (T*j)<T) :
    T*L*i+1<P ∧ P+1<T*L*(i+1) := by
  have l:=Nat.mul_le_mul_left T (show L*i+1≤j by omega)
  have r:=Nat.mul_le_mul_left T (show j+1≤L*(i+1) by omega)
  simp only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at l r
  unfold rankDistance at near_
  rw [Nat.mul_add,Nat.mul_one] at ⊢
  omega

theorem forward_depth_bound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j h i : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (deep : h<n)
    (track : Track (mesh h i) ((j:ℝ)/2^n)) (half : normalizedStep f n j<1/2) :
    den h i+den h (i+1)≤forwardDen n j := by
  let v:=Orbit.question j (2^n)
  let T:=2^(v.2-n)
  let L:=2^(n-h)
  obtain ⟨big,_,_,step⟩:=all_numerator_code hf odd depth (by omega) js
  change n<v.2 at big
  have tr: (2:ℝ)^(v.2-n)=(T:ℝ):=by dsimp[T];norm_cast
  change normalizedStep f n j=(displacementNumerator n j:ℝ)/2^(v.2-n) at step
  rw [tr] at step
  have pos:0<(T:ℝ):=by dsimp[T];positivity
  rw [step] at half
  have bound:2*rankDistance v.1 (T*j)<T:=by
    change 2*displacementNumerator n j<T
    exact_mod_cast (show (2:ℝ)*displacementNumerator n j<T by linarith only [(div_lt_div_iff₀ pos (by norm_num : (0:ℝ)<2)).mp half])
  have tp:2≤T:=by dsimp[T];exact (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v.2-n by omega))
  obtain ⟨a,b⟩:=input_address deep odd track
  obtain ⟨ll,rr⟩:=expand_interior tp a b bound
  have e:T*L=2^(v.2-h):=by dsimp[T,L];rw [←pow_add];congr 1;omega
  change T*L*i+1<v.1 at ll;change v.1+1<T*L*(i+1) at rr
  rw [e] at ll rr
  have inside (t:ℕ) (le:2^(v.2-h)*i<t) (ri:t<2^(v.2-h)*(i+1)) : den h i+den h (i+1)≤den v.2 t:=by
    have d:=interior_den h i (v.2-h) t le ri
    rwa [show h+(v.2-h)=v.2 by omega] at d
  unfold forwardDen;dsimp only
  split
  · exact inside (v.1+1) (by omega) rr
  · exact inside (v.1-1) (by omega) (by omega)

theorem locked_forward_bound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    {s : Box} {h : ℕ} (lock_ : Locked s) (hm : s.m=2^h) (depth : 16≤n) (odd : j%2=1) (late : h<n) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7))
    (half : normalizedStep f n j<1/2) : s.b+s.d≤forwardDen n j := by
  obtain ⟨_,js,_,_,_⟩:=seed_data win
  have near_:|f ((j:ℝ)/2^n)-(j:ℝ)/2^n|<1/(2:ℝ)^n:=by
    apply (lt_div_iff₀ (by positivity)).mpr
    unfold normalizedStep at half
    linarith only [half,mul_comm |f ((j:ℝ)/2^n)-(j:ℝ)/2^n| ((2:ℝ)^n)]
  have w:=seed_for_small_step hf (by omega) win near_
  obtain ⟨i,fit,track⟩:=dyadic_near_track hf js.le late.le near_
  obtain ⟨at_,un⟩:=locked_depth lock_ hm
  have id:=un i fit (live_of_track ⟨track,touch_at_window track w⟩)
  have d:=forward_depth_bound hf (by omega) odd js late track half
  rw [id] at d
  have b:(mesh h s.j).b=den h s.j:=rfl
  have c:(mesh h s.j).d=den h (s.j+1):=rfl
  rw [←b,←c,←at_] at d
  exact d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ten_million_forward {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (odd : j%2=1) (late : 11432464<n) (win : (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7))
    (half : normalizedStep f n j<1/2) : 2^5716233<forwardDen n j := by
  exact MinkowskiSeparation.Jump.threshold.trans_le
    (locked_forward_bound hf (s:=cell10000000) (h:=10000000) locked10000000 rfl (by omega) odd (by omega) win half)

#print axioms forward_depth_bound
#print axioms ten_million_forward
end MinkowskiSeparation.Stern


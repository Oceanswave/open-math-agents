import NeighborSecantBound
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump OMA.S_oeis_a048820 Set
def AtPointLip (f:ℝ→ℝ) (x:ℝ):Prop:=∃ C:ℝ,0<C ∧ ∀t∈Icc (0:ℝ) 1,|f t-f x|≤C*|t-x|

theorem unit_image {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    f t∈Icc (0:ℝ) 1:=by
  have A:=Orbit.increasing hf (show (0:ℝ)∈Icc (0:ℝ) 1 by constructor <;> norm_num) ht ht.1
  have B:=Orbit.increasing hf ht (show (1:ℝ)∈Icc (0:ℝ) 1 by constructor <;> norm_num) ht.2
  exact ⟨hf.2.1 ▸ A,hf.2.2.1 ▸ B⟩

theorem secants_of_height_cap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Icc (0:ℝ) 1) {K:ℝ} (kp:0<K)
    (cap:∀n i:ℕ,i<2^n → Located n i (f x) → (heightPair n i:ℝ)^2≤K*2^n)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1):|f t-f x|≤12*K*|t-x|:=by
  apply near_pointwise_secant hf hx ht kp 0 (fun n _=>cap n)
  obtain ⟨a,b⟩:=unit_image hf hx
  obtain ⟨c,d⟩:=unit_image hf ht
  rw [pow_zero,div_one,abs_lt]
  constructor <;> linarith

theorem witness_pointwise_lip {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃x∈Icc a b,f x=x ∧ AtPointLip f x:=by
  obtain ⟨x,h,fx,K,H⟩:=bounded_witness hf ha hb ab fa fb
  have unit:x∈Icc (0:ℝ) 1:=⟨ha.1.le.trans h.1,by linarith only [h.2,hb.2]⟩
  have cap (n i:ℕ) (fit:i<2^n) (loc:Located n i (f x)):
      (heightPair n i:ℝ)^2≤((K:ℝ)+1)*2^n:=by
    rw [fx] at loc
    have B:(heightPair n i)^2≤K*2^n:=H n i fit loc
    exact_mod_cast B.trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  exact ⟨x,h,fx,12*((K:ℝ)+1),by positivity,secants_of_height_cap hf unit (by positivity) cap⟩

private theorem square_sum (a b:ℕ):(a+b)^2≤(max a b)^2+3*(a*b):=by
  rcases le_total a b with H|H
  · rw [max_eq_right H];nlinarith only [Nat.mul_le_mul_left a H]
  · rw [max_eq_left H];nlinarith only [Nat.mul_le_mul_right b H]

private theorem height_child (n j:ℕ):heightPair (n+1) j^2≤heightPair n (j/2)^2+3*areaPair n (j/2):=by
  rcases Nat.mod_two_eq_zero_or_one j with w|w
  · obtain ⟨i,rfl⟩:∃i,j=2*i:=⟨j/2,by omega⟩
    simp only [heightPair,areaPair,Bisection.Fourfold.den_even,Bisection.Fourfold.den_mid,Nat.mul_div_cancel_left _ (by decide:0<2),max_eq_right (Nat.le_add_right _ _)]
    exact square_sum _ _
  · obtain ⟨i,rfl⟩:∃i,j=2*i+1:=⟨j/2,by omega⟩
    rw [show (2*i+1)/2=i by omega]
    simp only [heightPair,areaPair,show 2*i+1+1=2*(i+1) by omega,Bisection.Fourfold.den_even,Bisection.Fourfold.den_mid,max_eq_left (Nat.le_add_left _ _)]
    exact square_sum _ _

private theorem located_parent {n i:ℕ} {y:ℝ} (H:Located (n+1) i y):Located n (i/2) y:=by
  have L:2*((i/2:ℕ):ℝ)≤(i:ℝ):=by exact_mod_cast (show 2*(i/2) ≤ i by omega)
  have U:(i:ℝ)+1≤2*(((i/2:ℕ):ℝ)+1):=by exact_mod_cast (show i+1≤2*(i/2+1) by omega)
  unfold Located at H ⊢
  rw [pow_succ] at H
  constructor <;> nlinarith only [H.1,H.2,L,U]

theorem height_of_area_cap {y K:ℝ} (kp:1≤K)
    (cap:∀n i:ℕ,i<2^n → Located n i y → (areaPair n i:ℝ)≤K*2^n):
    ∀n i:ℕ,i<2^n → Located n i y → (heightPair n i:ℝ)^2≤3*K*2^n:=by
  intro n
  induction n with
  | zero=>
    intro i fit _
    have eq:i=0:=by simpa using fit
    subst i
    norm_num [heightPair,den,vertex]
    linarith
  | succ n ih=>
    intro i fit loc
    have Fi:i/2<2^n:=by rw [pow_succ] at fit;omega
    have B:=ih (i/2) Fi (located_parent loc)
    have A:=cap n (i/2) Fi (located_parent loc)
    have step:(heightPair (n+1) i:ℝ)^2≤(heightPair n (i/2):ℝ)^2+3*areaPair n (i/2):=by exact_mod_cast height_child n i
    rw [pow_succ (2:ℝ) n]
    linarith only [step,B,A]

theorem area_of_pointwise {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    {C:ℝ} (cap:∀t∈Icc (0:ℝ) 1,|f t-f x|≤C*|t-x|)
    (n i:ℕ) (fit:i<2^n) (loc:Located n i (f x)) :
    (areaPair n i:ℝ)≤C*2^n:=by
  have P:0<(2:ℝ)^n:=by positivity
  obtain ⟨hl,L⟩:=mesh_value hf fit.le
  obtain ⟨hr,R⟩:=mesh_value hf (show i+1≤2^n by omega)
  have A:f (point n i)≤f x:=by rw [L];exact (div_le_iff₀ P).mpr (by linarith only [loc.1])
  have B:f x≤f (point n (i+1)):=by rw [R];push_cast;exact (le_div_iff₀ P).mpr (by linarith only [loc.2])
  have l:point n i≤x:=(LevelTest.mono_strict hf).le_iff_le hl hx |>.mp A
  have r:x≤point n (i+1):=(LevelTest.mono_strict hf).le_iff_le hx hr |>.mp B
  have ca:=cap _ hl
  have cb:=cap _ hr
  rw [abs_of_nonpos (sub_nonpos.mpr A),abs_of_nonpos (sub_nonpos.mpr l),L] at ca
  rw [abs_of_nonneg (sub_nonneg.mpr B),abs_of_nonneg (sub_nonneg.mpr r),R] at cb
  have W:=width n i fit
  have ap:0<(areaPair n i:ℝ):=by exact_mod_cast Nat.mul_pos (positive n i) (positive n (i+1))
  have E:((areaPair n i:ℕ):ℝ)=((vertex n i).2:ℝ)*(vertex n (i+1)).2:=by simp [areaPair,den]
  rw [←E] at W
  have bound:1/(2:ℝ)^n≤C*(point n (i+1)-point n i):=by push_cast at cb;rw [add_div] at cb;linarith only [ca,cb]
  rw [W,mul_one_div] at bound
  have V:=(div_le_div_iff₀ P ap).mp bound
  simpa only [one_mul] using V

theorem pointwise_area_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1):
    AtPointLip f x ↔ ∃K:ℝ,1≤K ∧ ∀n i:ℕ,i<2^n → Located n i (f x) → (areaPair n i:ℝ)≤K*2^n:=by
  constructor
  · rintro ⟨C,_,cap⟩
    refine ⟨max 1 C,le_max_left _ _,fun n i fit loc=>?_⟩
    exact (area_of_pointwise hf hx cap n i fit loc).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · rintro ⟨K,kp,cap⟩
    refine ⟨12*(3*K),by positivity,secants_of_height_cap hf hx (by positivity) (height_of_area_cap kp cap)⟩
#print axioms witness_pointwise_lip
#print axioms pointwise_area_iff
end MinkowskiSeparation.CenterGrowth

import SplitTwoStepCensus
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820 MinkowskiSeparation.Stern

theorem directional_distance {n i:ℕ} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (cand:splitCandidate n i)
    (stay:f (((2*i+1:ℕ):ℝ)/2^(n+1))∈splitBand n i):
    let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
    let travel:=(2:ℝ)^(n+1)*|f z-z|
    (leftWeight n i≤rightWeight n i → ((mesh n i).d:ℝ)*travel≤leftWeight n i) ∧
    (rightWeight n i≤leftWeight n i → ((mesh n i).b:ℝ)*travel≤rightWeight n i):=by
  let a:ℝ:=(mesh n i).a
  let b:ℝ:=(mesh n i).b
  let c:ℝ:=(mesh n i).c
  let d:ℝ:=(mesh n i).d
  let J:ℝ:=(2*i+1:ℕ)
  let M:ℝ:=2^(n+1)
  let u:ℝ:=leftWeight n i
  let v:ℝ:=rightWeight n i
  have mp:0<M:=by dsimp [M];positivity
  have bp:0<b:=by dsimp [b,mesh];exact_mod_cast positive n i
  have dp:0<d:=by dsimp [d,mesh];exact_mod_cast positive n (i+1)
  have U:u=M*c-J*d:=by dsimp [u,M,c,J,d,leftWeight,mesh];push_cast;rfl
  have V:v=J*b-M*a:=by dsimp [v,M,a,J,b,rightWeight,mesh];push_cast;rfl
  have eq:v-u=J*(b+d)-M*(a+c):=by rw [U,V];ring
  have fit:=cand.1
  have inside:2*i+1≤2^(n+1):=by rw [pow_succ];omega
  obtain ⟨ymem,fy⟩:=mesh_value hf inside
  change centralValue n i∈Icc (0:ℝ) 1 at ymem
  change f (centralValue n i)=J/M at fy
  rw [central_is_mediant] at ymem fy
  change (a+c)/(b+d)∈Icc (0:ℝ) 1 at ymem
  change f ((a+c)/(b+d))=J/M at fy
  have mem:J/M∈Icc (0:ℝ) 1:=⟨by dsimp [J,M];positivity,(div_le_one mp).mpr (by dsimp [J,M];exact_mod_cast inside)⟩
  have bounds:a/b≤f (J/M) ∧ f (J/M)≤c/d:=⟨(le_max_right ..).trans ((le_max_right ..).trans stay.1),(stay.2.trans (min_le_right ..)).trans (min_le_right ..)⟩
  change (_ → d*(M*|f (J/M)-J/M|)≤u) ∧ (_ → b*(M*|f (J/M)-J/M|)≤v)
  constructor
  · intro ord
    have le:u≤v:=by dsimp [u,v];exact_mod_cast ord
    have loc:(a+c)/(b+d)≤J/M:=(div_le_div_iff₀ (add_pos bp dp) mp).mpr (by linarith only [le,eq,mul_comm M (a+c)])
    have fwd:=Orbit.increasing hf ymem mem loc
    rw [fy] at fwd
    rw [abs_of_nonneg (sub_nonneg.mpr fwd),U]
    have bd: f (J/M)*d≤c:=(le_div_iff₀ dp).mp bounds.2
    have jm:M*(J/M)=J:=mul_div_cancel₀ _ mp.ne'
    nlinarith only [mul_le_mul_of_nonneg_left bd mp.le,congrArg (·*d) jm]
  · intro ord
    have le:v≤u:=by dsimp [u,v];exact_mod_cast ord
    have loc:J/M≤(a+c)/(b+d):=(div_le_div_iff₀ mp (add_pos bp dp)).mpr (by linarith only [le,eq,mul_comm M (a+c)])
    have back:=Orbit.increasing hf mem ymem loc
    rw [fy] at back
    rw [abs_of_nonpos (sub_nonpos.mpr back),V]
    have bd:a≤f (J/M)*b:=(div_le_iff₀ bp).mp bounds.1
    have jm:M*(J/M)=J:=mul_div_cancel₀ _ mp.ne'
    nlinarith only [mul_le_mul_of_nonneg_left bd mp.le,congrArg (·*b) jm]

private theorem product_cap {d u M T x:ℝ} (mp:0<M) (tp:0<T) (dp:0≤d)
    (lb:1/(M*T)≤x) (hi:d*(M*x)≤u):d≤T*u:=by
  have h:1≤x*(M*T):=(div_le_iff₀ (mul_pos mp tp)).mp lb
  nlinarith only [mul_le_mul_of_nonneg_left h dp,mul_le_mul_of_nonneg_left hi tp.le]

theorem directional_budget {n i k:ℕ} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (cand:splitCandidate n i)
    (stay:f (((2*i+1:ℕ):ℝ)/2^(n+1))∈splitBand n i):
    let U:=leftWeight n i;let V:=rightWeight n i
    (U≤V → U≤(k:ℤ)*(V-U) → ((mesh n i).d:ℤ)≤2^k*U) ∧
    (V≤U → V≤(k:ℤ)*(U-V) → ((mesh n i).b:ℤ)≤2^k*V):=by
  obtain ⟨up,down⟩:=directional_distance hf cand stay
  let U:=leftWeight n i
  let V:=rightWeight n i
  let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
  have large (bad:¬((k:ℤ)*U<(k+1:ℤ)*V ∧ (k:ℤ)*V<(k+1:ℤ)*U)):
      1/((2:ℝ)^(n+1)*2^k)≤|f z-z|:=by
    rw [←pow_add]
    exact le_of_not_gt (fun h=>bad ((balanced_step hf cand.1 k).mp h))
  constructor
  · intro ord fail
    have low:=large (fun h=>by dsimp only [U,V] at *;nlinarith only [fail,h.2])
    exact_mod_cast product_cap (by positivity) (by positivity) (by positivity) low (up ord)
  · intro ord fail
    have low:=large (fun h=>by dsimp only [U,V] at *;nlinarith only [fail,h.1])
    exact_mod_cast product_cap (by positivity) (by positivity) (by positivity) low (down ord)

#print axioms directional_distance
#print axioms directional_budget
end MinkowskiSeparation.MixedGrowth.LocalSplit

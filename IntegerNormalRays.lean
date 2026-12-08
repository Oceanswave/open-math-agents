import IntegerNormalCells
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection CenterGrowth

theorem separated_ray {x:ℝ} (xp:0≤x) (ray:∀ n,normalCell n (address x n)) (a j:ℕ):
    1/(2:ℝ)^(3*a+4)≤|x-(j:ℝ)/2^a|:=by
  let n:=3*a+4
  let u:=address x a
  let v:=address x n
  let T:ℕ:=2^(2*a+4)
  have A:= (ray n).2.2.2.2.2 ⟨a,by dsimp [n];omega⟩ (by rfl)
  unfold interiorWord at A
  dsimp only [Fin.val_mk] at A
  change T*(v/2^(n-a)) < v/2^(n-n) ∧ v/2^(n-n)+1<T*(v/2^(n-a)+1) at A
  have div:v/2^(n-a)=u:=address_div xp (by dsimp [n];omega)
  simp only [Nat.sub_self,pow_zero,Nat.div_one,div] at A
  have bounds:=cell_address xp n
  change (v:ℝ)≤(2:ℝ)^n*x ∧ (2:ℝ)^n*x<(v:ℝ)+1 at bounds
  have fac:(2:ℝ)^n=(T:ℝ)*2^a:=by dsimp [n,T];push_cast;rw [←pow_add];congr 1;omega
  have prod:(2:ℝ)^n*((j:ℝ)/2^a)=T*j:=by rw [fac];field_simp
  have pos:0<(2:ℝ)^n:=by positivity
  apply (div_le_iff₀ pos).mpr
  by_cases side:j≤u
  · have below:T*j+1≤v:=by have le:=Nat.mul_le_mul_left T side;omega
    have belowR:(T:ℝ)*j+1≤(v:ℝ):=by exact_mod_cast below
    have ab:=mul_le_mul_of_nonneg_left (le_abs_self (x-(j:ℝ)/2^a)) pos.le
    nlinarith only [belowR,bounds.1,prod,ab]
  · have above:v+2≤T*j:=by have le:=Nat.mul_le_mul_left T (show u+1≤j by omega);omega
    have aboveR:(v:ℝ)+2≤(T:ℝ)*j:=by exact_mod_cast above
    have ab:=mul_le_mul_of_nonneg_left (neg_le_abs (x-(j:ℝ)/2^a)) pos.le
    nlinarith only [aboveR,bounds.2,prod,ab]

theorem finite_dyadic_of_ray {x:ℝ} (xp:0≤x) (ray:∀ n,normalCell n (address x n)):
    ¬DyadicLiouville x:=by
  intro li
  obtain ⟨a,j,ap,_,err⟩:=li 8
  have gap:=separated_ray xp ray a j
  have cap:1/((2:ℝ)^a)^8≤1/(2:ℝ)^(3*a+4):=by
    rw [←pow_mul];apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge gap) (err.trans_le cap)

theorem exact_normal_ray {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (seed:x∈Bisection.cell 16 27549):
    (∀ n,normalCell n (address x n)) ↔ f x=x ∧ ExponentAtMostTwo x:=by
  have win:=MinkowskiSeparation.Bisection.seed_open seed
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  constructor
  · intro ray
    have fx:f x=x:=by
      by_contra ne
      obtain ⟨n,escape⟩:=eventually_no_live hf ⟨half.1.le,by linarith [half.2]⟩ ne
      let i:=address x n
      obtain ⟨sz,_,_,L,R,_⟩:=ray n
      have hit:Located n i x:=⟨(cell_address half.1.le n).1,(cell_address half.1.le n).2.le⟩
      apply escape n le_rfl i sz hit
      refine ⟨?_,L,R⟩
      have overlap:overlaps n i 16 27549:=(overlap_iff ..).mpr ⟨x,mem_cell.mpr hit,seed⟩
      obtain ⟨a,b⟩:=overlap
      change 27549*2^n≤65536*(i+1) ∧ 65536*i≤27550*2^n
      constructor
      · simpa only [show (2:ℕ)^16=65536 by decide,Nat.mul_comm (i+1) 65536] using b
      · simpa only [show (2:ℕ)^16=65536 by decide,Nat.mul_comm i 65536,show (27549:ℕ)+1=27550 by decide] using a
    refine ⟨fx,?_⟩
    exact ((fixed_dichotomy hf half fx).resolve_left (finite_dyadic_of_ray half.1.le ray)).2
  · rintro ⟨fx,two⟩ n
    exact normal_cell_of_exponent hf win fx two n

#print axioms finite_dyadic_of_ray
#print axioms exact_normal_ray
end MinkowskiSeparation.MixedGrowth


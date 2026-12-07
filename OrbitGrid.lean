import DyadicFiber
import OrbitBracket
import FixedDiameter
open private OMA.R_oeis_a048820_R1.branch_value OMA.R_oeis_a048820_R1.crossing_preimage from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem safe_mesh {m k : ℕ} (mem : (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)) :
    4 ≤ m ∧ 0<(k:ℝ)/2^m-1/2^m ∧ (k:ℝ)/2^m+1/2^m<1/2 := by
  have large : 4 ≤ m := by
    by_contra! small
    let v:=k*2^(3-m)
    have poweq : (2:ℝ)^m*2^(3-m)=8 := by rw [←pow_add,show m+(3-m)=3 by omega];norm_num
    have ev : (v:ℝ)=8*((k:ℝ)/2^m) := by
      dsimp [v];push_cast
      rw [←poweq]
      field_simp
    have low : (3:ℝ)<v := by linarith [mem.1]
    have high : (v:ℝ)<4 := by linarith [mem.2]
    have low' : 3<v := by exact_mod_cast low
    have high' : v<4 := by exact_mod_cast high
    omega
  have bound : (16:ℝ)≤2^m := by calc
    (16:ℝ) = 2^4 := by norm_num
    _ ≤ 2^m := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) large
  have e : (1:ℝ)/2^m≤1/16 := by gcongr
  exact ⟨large,by linarith [mem.1],by linarith [mem.2]⟩

theorem strict_bracket {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (odd : k%2=1)
    (mem : (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)) (stay : ∀ n : ℕ, |(f^[n]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|≤1/2^m) :
    ∃ a∈Ioo (0:ℝ) (1/2), ∃ b∈Ioo (0:ℝ) (1/2), f a=a ∧ f b=b ∧ a<(k:ℝ)/2^m ∧ (k:ℝ)/2^m<b := by
  obtain ⟨four,lo,hi⟩:=safe_mesh mem
  obtain ⟨a,ha,b,hb,fa,fb,ar,rb⟩:=bracket hf mem lo hi stay
  have fit : k≤2^m := by
    have less : (k:ℝ)/2^m<1 := by linarith [mem.2]
    exact_mod_cast ((div_lt_one (by positivity)).mp less).le
  have ne:=no_dyadic_fixed hf (by omega : 2 ≤ m) odd fit
  exact ⟨a,ha,b,hb,fa,fb,ar.lt_of_ne (by rintro rfl;exact ne fa),rb.lt_of_ne (by rintro rfl;exact ne fb)⟩

theorem uniform_cell {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {n : ℕ}
    (one : (MinkowskiMidpoints.rowsR n).length=1) : ∃ j : ℕ,
    ∀ x∈Ioo (0:ℝ) (1/2), f x=x → (j:ℝ)≤2^(n+5)*x ∧ 2^(n+5)*x≤j+1 := by
  open MinkowskiMidpoints in
    rw [←residual_eq,List.length_map] at one
  have card : (CapturedTuple.live n).length=1 := by
    change (MinkowskiMidpoints.tupleLayer n).length=1
    rwa [←MinkowskiMidpoints.tuple_layer_eq,List.length_map]
  obtain ⟨u,row⟩:=List.length_eq_one_iff.mp card
  let J:=u.2.2.2.2
  refine ⟨13*2^n+J,?_⟩
  intro x hx fx
  obtain ⟨s,hs,loc,hit⟩:=OMA.R_oeis_a048820_R1.crossing_preimage hf (OMA.half_localization f hf x hx fx) fx
  have value:=OMA.R_oeis_a048820_R1.branch_value hf (show s∈Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.le⟩)
  rw [←loc,fx] at value
  obtain ⟨w,wm,low,high⟩:=CapturedTuple.cover hf ⟨hs.1.le,hs.2.le⟩ hit n
  rw [row,List.mem_singleton] at wm
  subst w
  change (J:ℝ)≤2^n*f s at low
  change (2:ℝ)^n*f s≤J+1 at high
  have scale:=congrArg ((2:ℝ)^n*·) (show 32*x=13+f s by linarith)
  push_cast;rw [pow_add];norm_num
  constructor <;> nlinarith only [scale,low,high]

theorem empty_interior {s m k : ℕ} (ms : m ≤ s) (odd : k%2=1)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f)
    (all : ∃ j : ℕ, ∀ z∈Ioo (0:ℝ) (1/2), f z=z → (j:ℝ)≤2^s*z ∧ 2^s*z≤j+1)
    (mem : (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)) :
    ∃ i : ℕ, 1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m| := by
  by_contra! stay
  obtain ⟨a,ha,b,hb,fa,fb,ar,rb⟩:=strict_bracket hf odd mem stay
  obtain ⟨j,cell⟩:=all
  let K:=2^(s-m)*k
  have scale : (2:ℝ)^s*((k:ℝ)/2^m)=(K:ℝ) := by
    have e : s-m+m=s := by omega
    conv_lhs=>rw [←e,pow_add]
    dsimp [K];push_cast;field_simp
  have lb : j<K := by
    exact_mod_cast (show (j:ℝ)<K from scale ▸ (cell a ha fa).1.trans_lt (mul_lt_mul_of_pos_left ar (by positivity)))
  have ub : K<j+1 := by
    exact_mod_cast (show (K:ℝ)<(j:ℝ)+1 from scale ▸ (mul_lt_mul_of_pos_left rb (by positivity)).trans_le (cell b hb fb).2)
  omega
end MinkowskiLocalSlopes.Mesh.Orbit


import RationalLevelComparison
import IntervalOrbitCrossing
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MixedGrowth.Chords

theorem twice_image {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b y:ℝ} (A:0≤a) (ab:a≤b)
    (B:b≤1) (Y:y∈Icc (0:ℝ) 1):
    f y∈(f^[2]) '' Icc a b ↔ f a≤y ∧ y≤f b:=by
  have unit:Icc a b⊆Icc (0:ℝ) 1:=fun x h=>⟨A.trans h.1,h.2.trans B⟩
  have ord:=(mono_strict hf).monotoneOn
  constructor
  · rintro ⟨x,hx,eq⟩
    have e:f x=y:=(mono_strict hf).injOn (unit_iterate hf (unit hx) 1) Y eq
    rw [←e]
    exact ⟨ord (unit (left_mem_Icc.mpr ab)) (unit hx) hx.1,ord (unit hx) (unit (right_mem_Icc.mpr ab)) hx.2⟩
  · intro between
    obtain ⟨x,hx,e⟩:=intermediate_value_Icc ab (hf.1.mono unit) between
    exact ⟨x,hx,congrArg f e⟩

theorem rational_second_image {p q:ℕ} (pq:p<q):
    ∃e j d i:ℕ, ∀a b c h:ℕ,0<b → 0<h → a≤b → c≤h → a*h≤c*b →
    ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    (f ((p:ℝ)/q)∈(f^[2]) '' Icc ((a:ℝ)/b) ((c:ℝ)/h) ↔
      (levelCompare (mesh e j) (mesh d i) a b).1=true ∧
      (levelCompare (mesh e j) (mesh d i) c h).2=true):=by
  obtain ⟨e,j,d,i,idx,dp,per,rep⟩:=rational_word pq
  refine ⟨e,j,d,i,?_⟩
  intro a b c h bp hp aa cc ac f hf
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have H:0<(h:ℝ):=by exact_mod_cast hp
  have Q:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have ord:(a:ℝ)/b≤(c:ℝ)/h:=(div_le_div_iff₀ B H).mpr (by exact_mod_cast ac)
  have top:(c:ℝ)/h≤1:=(div_le_one H).mpr (by exact_mod_cast cc)
  have Y:(p:ℝ)/q∈Icc (0:ℝ) 1:=⟨div_nonneg (by positivity) Q.le,(div_le_one Q).mpr (by exact_mod_cast pq.le)⟩
  rw [twice_image hf (div_nonneg (by positivity) B.le) ord top Y,rep]
  exact and_congr (level_compare_correct idx per dp bp aa hf).1.symm (level_compare_correct idx per dp hp cc hf).2.symm
#print axioms twice_image
#print axioms rational_second_image
end MinkowskiSeparation.LevelTest

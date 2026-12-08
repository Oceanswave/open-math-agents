import NormalDecisionEquivalence
import FullFiveEquivalence
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Bisection Set

theorem five_iff_integer_prefixes : (type_of% @OMA.S_oeis_a048820.main) ↔ UniformCellDecision:=by
  let hf:=MinkowskiConstruction.exists_question
  rw [five_iff,←lower_uniqueness_iff hf,decision_iff_unique hf]
  have inner {z:ℝ} (win:z∈Ioo (5/12:ℝ) (3/7)):z∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  constructor
  · intro all l hl u hu fl fu _ _
    exact all l (inner hl) u (inner hu) fl fu
  · intro all x hx y hy fx fy
    obtain ⟨l,u,wl,wu,fl,fu,tl,tu,bound⟩:=extremal_exponents hf
    have same:=all l wl u wu fl fu tl tu
    have X:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf hx fx)
    have Y:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf hy fy)
    obtain ⟨lx,xu⟩:=bound x ⟨X.1.le,X.2.le⟩ fx
    obtain ⟨ly,yu⟩:=bound y ⟨Y.1.le,Y.2.le⟩ fy
    exact le_antisymm (xu.trans (same ▸ ly)) (yu.trans (same ▸ lx))

#print axioms five_iff_integer_prefixes
end MinkowskiSeparation.MixedGrowth


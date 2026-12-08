import ReversalPrefixGrowth
import TangentContactBlocks
namespace MinkowskiLocalSlopes.Mesh.Blocks.Base32
open MinkowskiSeparation MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 Set

theorem diameter_at_prefix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (fa:f a=a) (fb:f b=b)
    {d h j:ℕ} (ia:indexAt a d=j) (ib:indexAt b d=j) (growth:2^h≤area d j):
    |a-b|≤1/(2:ℝ)^h:=by
  have box {x:ℝ} (hx:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (idx:indexAt x d=j):
      j<2^d ∧ point d j≤x ∧ x≤point d (j+1):=by
    have nd:Nondyadic x:=fun k i=>Orbit.no_left_dyadic hf hx fx k i
    have cell:=fixed_cell hf ⟨hx.1.le,by linarith [hx.2]⟩ fx nd d
    change address x d=j at idx
    dsimp only at cell
    rwa [idx] at cell
  obtain ⟨fit,al,ar⟩:=box ha fa ia
  obtain ⟨_,bl,br⟩:=box hb fb ib
  have span:=width d j fit
  have sz:(2:ℝ)^h≤(vertex d j).2*(vertex d (j+1)).2:=by exact_mod_cast growth
  have inv:=one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^h) sz
  rw [abs_le]
  constructor <;> linarith only [al,ar,bl,br,span,inv]

theorem block_diameter {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (fa:f a=a) (fb:f b=b)
    (w m j:ℕ) (ia:indexAt a (w*m)=j) (ib:indexAt b (w*m)=j):
    |a-b|≤1/(2:ℝ)^(logGain w m j):=diameter_at_prefix hf ha hb fa fb ia ib (log_gain_bound w m j)

theorem block_reversal_depth {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (w m j:ℕ)
    (same:∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → indexAt x (w*m)=j)
    (room:w*m≤logGain w m j) {n i:ℕ} (rev:reversedEdge n i):logGain w m j<n:=by
  apply reversal_after_prefix hf room _ rev
  intro x hx fx
  rw [same x hx fx];exact log_gain_bound w m j

#print axioms diameter_at_prefix
#print axioms block_diameter
#print axioms block_reversal_depth
end MinkowskiLocalSlopes.Mesh.Blocks.Base32


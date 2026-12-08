import ConstantWindowReflection
open private OMA.P_oeis_a048820_R1_H2.minkRange from HalfLocal
namespace MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open Finset Set MinkowskiCF OMA.S_oeis_a048820

noncomputable def halfImage (f:ℝ→ℝ) (x:ℝ):ℝ:=f x/2
noncomputable def cfLength (x:ℝ):ℕ→ℕ
  | 0=>0
  | m+1=>coefficient x+cfLength (G x) m
noncomputable def runValue (w:ℕ) (x:ℝ):ℕ→ℕ
  | 0=>0
  | m+1=>(coefficient x+1-w)+runValue w (G x) m
noncomputable def windowSum (w:ℕ) (y:ℝ) (n:ℕ):ℕ:=∑ i∈range n,equalAt y i w

theorem gauss_half_step {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Ioo (0:ℝ) 1)
    (irr:Irrational (halfImage f x)):
    let y:=halfImage f x
    let z:=halfImage f (G x)
    0<y ∧ G x∈Ioo (0:ℝ) 1 ∧ Irrational z ∧ 0<z ∧ z<1/2 ∧ (2:ℝ)^(coefficient x)*y=1-z:=by
  let y:=halfImage f x
  let z:=halfImage f (G x)
  obtain ⟨rangeG,eq⟩:=gauss_equation hf hx
  have mul:(2:ℝ)^(coefficient x)*y=1-z:=by dsimp [y,z,halfImage];linarith only [eq]
  have irr':Irrational z:=by
    have m:=irr.natCast_mul (Nat.two_pow_pos (coefficient x)).ne'
    push_cast at m
    change Irrational ((2:ℝ)^(coefficient x)*y) at m
    have mir:=m.natCast_sub 1
    simpa only [Nat.cast_one,mul,sub_sub_cancel] using mir
  have fr:=OMA.P_oeis_a048820_R1_H2.minkRange hf _ (show G x∈Icc (0:ℝ) 1 from ⟨rangeG.1,rangeG.2.le⟩)
  have fr':=OMA.P_oeis_a048820_R1_H2.minkRange hf _ (show x∈Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2.le⟩)
  have zp:0<z:=lt_of_le_of_ne (by dsimp [z,halfImage];linarith [fr.1]) irr'.ne_zero.symm
  have zu:z<1/2:=by
    refine lt_of_le_of_ne (by dsimp [z,halfImage];linarith [fr.2]) ?_
    simpa using (irrational_iff_ne_rational z).mp irr' 1 2 (by decide)
  have gp:0<G x:=lt_of_le_of_ne rangeG.1 (by intro e;apply irr'.ne_zero;change f (G x)/2=0;rw [←e,hf.2.1];norm_num)
  exact ⟨lt_of_le_of_ne (by dsimp [y,halfImage];linarith [fr'.1]) irr.ne_zero.symm,
    ⟨gp,rangeG.2⟩,irr',zp,zu,mul⟩

theorem sum_initial_windows (a w:ℕ) (pos:0<w):
    (∑ i∈range a,if i+w≤a then 1 else 0)=a+1-w:=by
  rw [sum_boole]
  have eq:(range a).filter (fun i=>i+w≤a)=range (a+1-w):=by
    ext i;simp only [Finset.mem_filter,Finset.mem_range];omega
  simp [eq]

theorem gauss_window_sum {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Ioo (0:ℝ) 1)
    (irr:Irrational (halfImage f x)) (n:ℕ) {w:ℕ} (width:w=3 ∨ w=4):
    windowSum w (halfImage f x) (coefficient x+n)=coefficient x+1-w+windowSum w (halfImage f (G x)) n:=by
  obtain ⟨yp,_,iz,zp,zu,mul⟩:=gauss_half_step hf hx irr
  have lower:1/2<(2:ℝ)^(coefficient x)*halfImage f x:=by linarith only [mul,zu]
  have upper:(2:ℝ)^(coefficient x)*halfImage f x<1:=by linarith only [mul,zp]
  unfold windowSum
  rw [sum_range_add]
  congr 1
  · rw [←sum_initial_windows (coefficient x) w (by omega)]
    apply sum_congr rfl
    intro i hi
    exact prefix_constant yp upper lower (Finset.mem_range.mp hi) width
  · apply sum_congr rfl
    intro i _
    rw [equal_shift mul,equal_reflect zp (by linarith) iz i width]

theorem run_count_exact {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Ioo (0:ℝ) 1)
    (irr:Irrational (halfImage f x)) (m:ℕ) {w:ℕ} (width:w=3 ∨ w=4):
    windowSum w (halfImage f x) (cfLength x m)=runValue w x m:=by
  induction m generalizing x with
  | zero=>simp [cfLength,windowSum,runValue]
  | succ m ih=>
    obtain ⟨_,hg,irr',_,_,_⟩:=gauss_half_step hf hx irr
    rw [cfLength,gauss_window_sum hf hx irr _ width,runValue,ih hg irr']

#print axioms gauss_half_step
#print axioms gauss_window_sum
#print axioms run_count_exact
end MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency


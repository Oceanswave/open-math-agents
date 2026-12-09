import RationalLevelQuadratic
import LocalSplitOrbit
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.LocalSplit

def levelCompare (s t:Box) (p q:ℕ):Bool×Bool:=
  if s.b*p<s.a*q then (true,false)
  else if s.c*q<s.d*p then (false,true)
  else
    let uv:=coordinates s p q
    let l:=(t.a*uv.1+t.c*uv.2)*(uv.1+uv.2)
    let r:=uv.2*(t.b*uv.1+t.d*uv.2)
    (decide (r≤l),decide (l≤r))

theorem level_compare_correct {e j d i p q:ℕ} (idx:j<2^e) (per:i<2^d) (dp:0<d)
    (qp:0<q) (pq:p≤q) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    let y:=((j:ℝ)+(i:ℝ)/((2:ℝ)^d-1))/(2:ℝ)^e
    let w:=levelCompare (mesh e j) (mesh d i) p q
    (w.1=true ↔ f ((p:ℝ)/q)≤y) ∧ (w.2=true ↔ y≤f ((p:ℝ)/q)):=by
  let s:=mesh e j
  let t:=mesh d i
  let x:ℝ:=(p:ℝ)/q
  let y:=((j:ℝ)+(i:ℝ)/((2:ℝ)^d-1))/(2:ℝ)^e
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have X:x∈Icc (0:ℝ) 1:=⟨div_nonneg (by positivity) Q.le,(div_le_one Q).mpr (by exact_mod_cast pq)⟩
  have B:0<(s.b:ℝ):=by exact_mod_cast positive e j
  have D:0<(s.d:ℝ):=by exact_mod_cast positive e (j+1)
  have V:0<(2:ℝ)^d-1:=sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have den:0<(2:ℝ)^e:=by positivity
  have between:(i:ℝ)/((2:ℝ)^d-1)∈Icc (0:ℝ) 1:=by
    refine ⟨div_nonneg (by positivity) V.le,(div_le_one V).mpr ?_⟩
    have h:i+1≤2^d:=per
    have H:((i+1:ℕ):ℝ)≤2^d:=by exact_mod_cast h
    push_cast at H;linarith
  have L:=mesh_value hf idx.le
  have R:=mesh_value hf (Nat.succ_le_of_lt idx)
  change ((_ : Bool)=true ↔ f x≤y) ∧ ((_ : Bool)=true ↔ y≤f x)
  change ((levelCompare s t p q).1=true ↔ _) ∧ ((levelCompare s t p q).2=true ↔ _)
  unfold levelCompare
  split
  · rename_i left
    have lt:x<point e j:=(div_lt_div_iff₀ Q B).mpr (by exact_mod_cast (show p*s.b<s.a*q by simpa [Nat.mul_comm] using left))
    have small: f x<y:=by
      have h:=mono_strict hf X L.1 lt
      rw [L.2] at h
      exact h.trans_le (div_le_div_of_nonneg_right (le_add_of_nonneg_right between.1) den.le)
    simp [small.le,small.not_ge]
  split
  · rename_i right
    have lt:point e (j+1)<x:=(div_lt_div_iff₀ D Q).mpr (by exact_mod_cast (show s.c*q<p*s.d by simpa [Nat.mul_comm] using right))
    have large:y<f x:=by
      have h:=mono_strict hf R.1 X lt
      rw [R.2,Nat.cast_add_one] at h
      exact (div_le_div_of_nonneg_right (add_le_add_right between.2 (j:ℝ)) den.le).trans_lt h
    simp [large.le,large.not_ge]
  next left right=>
    let uv:=coordinates s p q
    have h:insideCell s p q:=⟨by omega,by simpa only [Nat.mul_comm] using le_of_not_gt right⟩
    obtain ⟨P,E⟩:=reconstruct (s:=s) (oriented e j idx) h
    change s.a*uv.1+s.c*uv.2=p at P
    change s.b*uv.1+s.d*uv.2=q at E
    have nz:0<uv.1+uv.2:=by
      by_contra! bad
      have u:uv.1=0:=by omega
      have v:uv.2=0:=by omega
      rw [u,v] at E;simp at E;omega
    have eq:Chart.frac s uv.1 uv.2=x:=by
      unfold Chart.frac x
      rw [←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add,P,←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add,E]
    have z:=rational_level_in_chart idx per dp hf (Nat.cast_nonneg uv.1) (Nat.cast_nonneg uv.2) (by exact_mod_cast nz)
    change (f (Chart.frac s uv.1 uv.2)≤y ↔ _) ∧ (y≤f (Chart.frac s uv.1 uv.2) ↔ _) at z
    rw [eq] at z
    simp only [decide_eq_true_eq]
    rw [z.1,z.2]
    unfold homogeneous
    rw [sub_nonneg,sub_nonpos]
    constructor <;> exact_mod_cast Iff.rfl
#print axioms level_compare_correct
end MinkowskiSeparation.LevelTest

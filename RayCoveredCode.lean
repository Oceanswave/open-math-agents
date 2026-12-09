import CentralFixedFreeGap
import ClippedOverlapScan
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

def rayCode (V:ℕ→ℕ→ℕ×ℕ) (m i p q a b:ℕ):Bool:=
  let j:=i+1;let v:=V m j;let D:ℤ:=(2:ℤ)^m*v.1-(j:ℤ)*v.2;let A:=D.natAbs
  let t:=fun w:ℕ=>if w≤2^m/A then (2^m/A-w)/v.2+1 else 0
  let k:=if A≤v.2 then Nat.log 2 (v.2/A)+1 else 0
  let s:=if 0<D then (t (V m i).2,k) else (k,t (V m (i+2)).2)
  let z:ℚ:=(j:ℚ)/2^m
  decide (j<2^m ∧ D≠0 ∧ 0<q ∧ 0<b ∧ p≤q ∧ a≤b ∧
    z-1/2^(m+s.1)≤(p:ℚ)/q ∧ (a:ℚ)/b≤z+1/2^(m+s.2))

theorem empty_code_late {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q a b:ℕ}
    (Q:0<q) (B:0<b) (P:p≤q) (A:a≤b)
    (free:∀t∈Icc ((p:ℝ)/q) ((a:ℝ)/b),f t≠t) (base:ℕ):
    ∃d:ℕ,clearCode vertex (base+(d+1)) p q a b=true:=by
  let l:ℚ:=(p:ℚ)/q;let u:ℚ:=(a:ℚ)/b
  let S:=Icc ((p:ℝ)/q) ((a:ℝ)/b)
  have unit:S⊆Icc (0:ℝ) 1:=fun t ht=>⟨(by positivity : 0≤(p:ℝ)/q).trans ht.1,
    ht.2.trans ((div_le_one (by exact_mod_cast B)).mpr (by exact_mod_cast A))⟩
  have cont:ContinuousOn (fun t=>|f t-t|) S:=((hf.1.mono unit).sub continuousOn_id).abs
  obtain ⟨gap,pos,G⟩:=isCompact_Icc.exists_forall_le' cont (a:=0) (fun t ht=>abs_pos.mpr (sub_ne_zero.mpr (free t ht)))
  obtain ⟨d,H⟩:=exists_pow_lt_of_lt_one pos (by norm_num : (1/2:ℝ)<1)
  let h:=base+(d+1)
  have small:1/(2:ℝ)^h<gap:=by
    have le:(1/2:ℝ)^h≤(1/2:ℝ)^d:=pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [h];omega)
    simpa [div_pow] using le.trans_lt H
  have miss:overlapsAt h l u=false:=by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j,fit,hit⟩:=List.any_eq_true.mp yes
    obtain ⟨x,mem,inbox⟩:=(intersects_correct ..).mp hit
    have X:x∈S:=by simpa [S,l,u] using mem
    obtain ⟨xd,fd⟩:=(graph_cell hf (List.mem_range.mp fit) (unit X)).mp inbox
    change (j:ℝ)/2^h≤x ∧ x≤((j:ℝ)+1)/2^h at xd
    change (j:ℝ)/2^h≤f x ∧ f x≤((j:ℝ)+1)/2^h at fd
    rw [add_div] at xd fd
    have close:|f x-x|≤1/2^h:=abs_le.mpr ⟨by linarith only [xd.2,fd.1],by linarith only [fd.2,xd.1]⟩
    exact (G x X).not_gt (close.trans_lt small)
  have eq:clearCode vertex h p q a b=(decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !overlapScan h l u):=by
    simp only [clearCode,overlapScan,overlapIndices,intersectsQ,mesh,l,u,Nat.cast_pow,Nat.cast_ofNat]
  exact ⟨d,by rw [eq,clipped_overlap_eq,miss];simp [Q,B,P,A]⟩

theorem ray_code_clears (m i p q a b base:ℕ) (pass:rayCode vertex m i p q a b=true):
    ∃d:ℕ,clearCode vertex (base+(d+1)) p q a b=true:=by
  let z:ℚ:=((i+1:ℕ):ℚ)/2^m
  let s:=rayStops m i
  change decide (i+1<2^m ∧ rayDet m (i+1)≠0 ∧ 0<q ∧ 0<b ∧ p≤q ∧ a≤b ∧
    z-1/2^(m+s.1)≤(p:ℚ)/q ∧ (a:ℚ)/b≤z+1/2^(m+s.2))=true at pass
  obtain ⟨fit,nz,Q,B,P,A,left,right⟩:=of_decide_eq_true pass
  let hf:=MinkowskiConstruction.exists_question
  apply empty_code_late hf Q B P A _ base
  intro x mem
  apply dyadic_gap hf fit nz x
  have L:=Rat.cast_le (K:=ℝ) |>.mpr left
  have R:=Rat.cast_le (K:=ℝ) |>.mpr right
  dsimp only [z,s] at L R
  push_cast at L R
  push_cast
  exact ⟨L.trans mem.1,mem.2.trans R⟩
#print axioms empty_code_late
#print axioms ray_code_clears
end MinkowskiSeparation.LevelTest


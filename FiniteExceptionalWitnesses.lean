import CountExceptionalGaps
import CompareExceptionalNames
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem comparison_sound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q P Q s:ℕ}
    {x y:ℝ} (hx:Exceptional f x) (hy:Exceptional f y) (nx:Names p q x) (ny:Names P Q y) {o:Ordering}
    (found:comparisonStage p q P Q s=some o):compare x y=o:=by
  unfold comparisonStage at found
  split at found
  · rename_i cert;obtain ⟨n,c⟩:=cert
    cases found;exact compare_lt_iff_lt.mpr ((less_certificate_iff nx ny).mpr ⟨n.val,c⟩)
  split at found
  · rename_i cert;obtain ⟨n,c⟩:=cert
    cases found;exact compare_gt_iff_gt.mpr ((less_certificate_iff ny nx).mpr ⟨n.val,c⟩)
  split at found
  · rename_i cert;obtain ⟨n,a,b,c⟩:=cert
    cases found
    have eq:=(same_certificate_iff hf hx.1 hy.1 hx.2.1 hy.2.1 hx.2.2 nx ny).mpr ⟨n.val,a.val,b.val,c⟩
    simp [eq]
  contradiction

def orderedWitnesses {k:ℕ} (c:Fin k→ℕ×ℕ):Prop:=
  (∀ i,integerWitness (c i).1 (c i).2) ∧ ∀ i j,i < j →
    ∃ n:ℕ,lessCertificate (c i).1 (c i).2 (c j).1 (c j).2 n

theorem finite_witness_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k:ℕ):
    (∃ x:Fin k→ℝ,StrictMono x ∧ ∀ i,Exceptional f (x i)) ↔ ∃ c:Fin k→ℕ×ℕ,orderedWitnesses c:=by
  constructor
  · rintro ⟨x,mono,ex⟩
    choose p q w nm using fun i=>(exceptional_names hf).mp (ex i)
    refine ⟨fun i=>(p i,q i),w,fun i j h=>?_⟩
    exact (less_certificate_iff (nm i) (nm j)).mp (mono h)
  · rintro ⟨c,w,order⟩
    choose x hx fx li nm using fun i=>name_of_witness hf (w i)
    exact ⟨x,fun i j h=>(less_certificate_iff (nm i) (nm j)).mpr (order i j h),fun i=>⟨hx i,fx i,li i⟩⟩

theorem count_from_integer_witnesses {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k:ℕ}
    {c:Fin k→ℕ×ℕ} (w:orderedWitnesses c):
    ∃ W:Finset ℝ,W.card=4*k+5 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z:=by
  classical
  obtain ⟨x,mono,all⟩:=(finite_witness_iff hf k).mpr ⟨c,w⟩
  let S:=Finset.univ.image x
  have size:S.card=k:=by
    rw [Finset.card_image_of_injective _ mono.injective];simp
  have good:∀ z∈S,Exceptional f z:=by
    rintro z hz;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz;exact all i
  simpa only [size] using four_per_exceptional hf S good

#print axioms comparison_sound
#print axioms finite_witness_iff
#print axioms count_from_integer_witnesses
end MinkowskiSeparation.MixedGrowth


import CompleteRayGapCover
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth
abbrev RayIndex:=ℕ×ℕ
def allowedRay (e:RayIndex):Prop:=e.2+1<2^e.1 ∧ rayDet e.1 (e.2+1)≠0
instance (e:RayIndex):Decidable (allowedRay e):=by unfold allowedRay;infer_instance

def rayWindow (e:RayIndex):ℚ×ℚ:=
  let m:=e.1;let i:=e.2;let z:=((i+1:ℕ):ℚ)/2^m;let s:=rayStops m i
  (z-1/2^(m+s.1),z+1/2^(m+s.2))

theorem real_window (e:RayIndex):rayGap e.1 e.2=Ioo ((rayWindow e).1:ℝ) ((rayWindow e).2:ℝ):=by
  simp [rayGap,rayWindow]

theorem closed_ray_free {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {e:RayIndex} (h:allowedRay e):
    ∀x∈Icc ((rayWindow e).1:ℝ) ((rayWindow e).2:ℝ),f x≠x:=by
  simpa [rayWindow] using dyadic_gap hf h.1 h.2

def rayChain (l u:ℚ):List RayIndex→Bool
  | []=>decide (u<l)
  | e::es=>let w:=rayWindow e
           decide (allowedRay e ∧ w.1≤l ∧ l≤w.2) && (decide (u≤w.2) || rayChain w.2 u es)

theorem chain_sound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (es:List RayIndex) (l u:ℚ)
    (accepted:rayChain l u es=true):∀x∈Icc (l:ℝ) u,f x≠x:=by
  induction es generalizing l with
  | nil=>
    have bad:u<l:=of_decide_eq_true accepted
    rintro x ⟨lo,hi⟩
    exact ((Rat.cast_lt (K:=ℝ)).mpr bad |>.not_ge (lo.trans hi)).elim
  | cons e es ih=>
    simp only [rayChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at accepted
    obtain ⟨⟨ok,left,_⟩,stop⟩:=accepted
    rintro x ⟨lo,hi⟩
    by_cases here:x≤((rayWindow e).2:ℝ)
    · exact closed_ray_free hf ok x ⟨(Rat.cast_le.mpr left).trans lo,here⟩
    · rcases stop with stop|more
      · exact (here (hi.trans (Rat.cast_le.mpr stop))).elim
      · exact ih (rayWindow e).2 more x ⟨(lt_of_not_ge here).le,hi⟩

theorem chain_of_cover (s:Finset RayIndex) (l u:ℚ)
    (cover:∀x:ℚ,l≤x → x≤u → ∃e∈s,allowedRay e ∧ (rayWindow e).1<x ∧ x<(rayWindow e).2):
    ∃es:List RayIndex,rayChain l u es=true:=by
  by_cases rev:u<l
  · exact ⟨[],by simpa [rayChain] using rev⟩
  obtain ⟨e,mem,valid,lo,hi⟩:=cover l le_rfl (le_of_not_gt rev)
  by_cases stop:u≤(rayWindow e).2
  · exact ⟨[e],by simp [rayChain,valid,lo.le,hi.le,stop]⟩
  have rest:∀x:ℚ,(rayWindow e).2≤x → x≤u → ∃v∈s.erase e,allowedRay v ∧ (rayWindow v).1<x ∧ x<(rayWindow v).2:=by
    intro x xlo xhi
    obtain ⟨v,mem,valid,low,high⟩:=cover x (hi.le.trans xlo) xhi
    have ne:v≠e:=fun eq=>(eq ▸ high).not_ge xlo
    exact ⟨v,Finset.mem_erase.mpr ⟨ne,mem⟩,valid,low,high⟩
  obtain ⟨es,good⟩:=chain_of_cover (s.erase e) (rayWindow e).2 u rest
  exact ⟨e::es,by simp [rayChain,valid,lo.le,hi.le,good]⟩
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem mem

theorem chain_complete {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (l u:ℚ)
    (unit:Icc (l:ℝ) (u:ℝ)⊆Ioo (0:ℝ) 1):
    (∀x∈Icc (l:ℝ) u,f x≠x) ↔ ∃es:List RayIndex,rayChain l u es=true:=by
  refine ⟨?_,fun ⟨es,H⟩=>chain_sound hf es l u H⟩
  intro free
  let T:={e:RayIndex // allowedRay e}
  let V:=fun e:T=>rayGap e.val.1 e.val.2
  have cover:(Icc (l:ℝ) (u:ℝ))⊆⋃e:T,V e:=by
    intro x hx
    obtain ⟨m,i,fit,nz,hit⟩:=(open_ray_cover hf (unit hx)).mp (free x hx)
    exact mem_iUnion.mpr ⟨⟨(m,i),fit,nz⟩,hit⟩
  obtain ⟨s,H⟩:=isCompact_Icc.elim_finite_subcover V (fun _=>isOpen_Ioo) cover
  classical
  apply chain_of_cover (s.image Subtype.val) l u
  intro x xl xu
  have mem:(x:ℝ)∈Icc (l:ℝ) (u:ℝ):=⟨Rat.cast_le.mpr xl,Rat.cast_le.mpr xu⟩
  obtain ⟨e,hs⟩:=mem_iUnion.mp (H mem)
  obtain ⟨inside,hit⟩:=mem_iUnion.mp hs
  change (x:ℝ)∈rayGap e.val.1 e.val.2 at hit
  rw [real_window e.val] at hit
  exact ⟨e.val,Finset.mem_image.mpr ⟨e,inside,rfl⟩,e.property,Rat.cast_lt.mp hit.1,Rat.cast_lt.mp hit.2⟩
#print axioms chain_sound
#print axioms chain_of_cover
#print axioms chain_complete
end MinkowskiSeparation.LevelTest


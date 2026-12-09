import SingleRowChains
import FiniteChainCovers
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh ChainCover

def coordinate (up:Bool) (x:ℝ):ℝ:=if up then x else -x
theorem before_coordinate (up:Bool) (x y:ℝ):before up x y ↔ coordinate up x<coordinate up y:=by
  cases up <;> simp [before,coordinate]
noncomputable def vin (up:Bool) (h j:ℕ):ℝ:=coordinate up (point h j)
noncomputable def vout (up:Bool) (h j:ℕ):ℝ:=coordinate up ((j:ℝ)/2^h)

theorem row_walk (up:Bool) (h:ℕ) (cs:List ℕ) (x y:ℝ):
    chain up (rowList h cs) x y ↔ (∀j∈cs,j≤2^h) ∧
      ChainCover.walk (vin up h) (vout up h) cs (coordinate up x) (coordinate up y):=by
  induction cs generalizing x with
  | nil=>simp [rowList,chain,ChainCover.walk,before_coordinate]
  | cons j cs ih=>
    change (j≤2^h ∧ before up x (point h j) ∧ chain up (rowList h cs) ((j:ℝ)/2^h) y) ↔ _
    rw [ih,before_coordinate]
    simp only [List.forall_mem_cons,ChainCover.walk,vin,vout]
    tauto

def rowCover (up:Bool) (h:ℕ) (x y:ℝ):Prop:=
  ∀t∈Icc (coordinate up y) (coordinate up x),∃j≤2^h,vout up h j<t ∧ t<vin up h j

theorem row_cover_iff (up:Bool) (h:ℕ) (x y:ℝ):rowCover up h x y ↔
    ∃cs:List ℕ,cs.Nodup ∧ cs.length≤2^h+1 ∧ chain up (rowList h cs) x y:=by
  let S:=Finset.range (2^h+1)
  have membership (j:ℕ):j∈S ↔ j≤2^h:=Finset.mem_range.trans Nat.lt_succ_iff
  have eqv:=finite_cover_iff (vin up h) (vout up h) S (coordinate up x) (coordinate up y)
  simpa only [rowCover,row_walk, membership, S, Finset.card_range,and_assoc] using eqv

theorem orbit_ever_iff_cover {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool):
    (∃k:ℕ,before up ((f^[k]) x) y) ↔ ∃h:ℕ,rowCover up h x y:=by
  constructor
  · rintro ⟨k,ok⟩
    obtain ⟨h,cs,_,valid⟩:=(one_row_iff hf X Y up k).mp ok
    obtain ⟨fit,walk_⟩:=(row_walk ..).mp valid
    refine ⟨h,fun t ht=>?_⟩
    obtain ⟨j,mem,rest⟩:=walk_covers walk_ t ht
    exact ⟨j,fit j mem,rest⟩
  · rintro ⟨h,cover⟩
    obtain ⟨cs,_,_,ok⟩:=(row_cover_iff ..).mp cover
    exact ⟨cs.length,(one_row_iff hf X Y up cs.length).mpr ⟨h,cs,rfl,ok⟩⟩

theorem cover_events {α β:Type*} [DecidableEq α] [LinearOrder β]
    (S:Finset α) (v h:α→β) (a b:β):
    (∀t∈Icc a b,∃j∈S,h j<t ∧ t<v j) ↔
    ∀z∈insert b (S.image h),z∈Icc a b → ∃j∈S,h j<z ∧ z<v j:=by
  constructor
  · exact fun all_ z _ hz=>all_ z hz
  · intro all_ t ht
    let E:=(insert b (S.image h)).filter (fun z=>t≤z)
    have B:b∈E:=Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,ht.2⟩
    let z:=E.min' ⟨b,B⟩
    have Z:z∈E:=Finset.min'_mem .. 
    obtain ⟨event,tz⟩:=Finset.mem_filter.mp Z
    have zb:z≤b:=Finset.min'_le _ _ B
    obtain ⟨j,hj,low,high⟩:=all_ z event ⟨ht.1.trans tz,zb⟩
    refine ⟨j,hj,?_,tz.trans_lt high⟩
    by_contra! bad
    have mem:h j∈E:=Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hj),bad⟩
    exact low.not_ge (Finset.min'_le _ _ mem)

def eventsPass (up:Bool) (h:ℕ) (x y:ℝ):Prop:=
  let S:=Finset.range (2^h+1)
  ∀t∈insert (coordinate up x) (S.image (vout up h)),
    t∈Icc (coordinate up y) (coordinate up x) → ∃j∈S,vout up h j<t ∧ t<vin up h j

theorem row_cover_events (up:Bool) (h:ℕ) (x y:ℝ):rowCover up h x y ↔ eventsPass up h x y:=by
  simpa only [rowCover, eventsPass,Finset.mem_range,Nat.lt_succ_iff] using
    cover_events (Finset.range (2^h+1)) (vin up h) (vout up h) (coordinate up y) (coordinate up x)

theorem orbit_ever_iff_events {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool):
    (∃k:ℕ,before up ((f^[k]) x) y) ↔ ∃h:ℕ,eventsPass up h x y:=by
  rw [orbit_ever_iff_cover hf X Y up]
  simp only [row_cover_events]
#print axioms row_cover_iff
#print axioms orbit_ever_iff_events
end MinkowskiSeparation.LevelTest

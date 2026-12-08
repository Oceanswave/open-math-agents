import FareyHeightEnclosure
namespace MinkowskiSeparation.Extremum
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def indexedCell : ℕ → ℕ → Box
  | 0,_=>root
  | n+1,j=>let s:=indexedCell n (j/2); if j%2=0 then s.left else s.right

theorem indexed_reachable (n j : ℕ) : Jump.Reach (indexedCell n j) := by
  induction n generalizing j with
  | zero=>exact Jump.root_reach
  | succ n ih=>rw [indexedCell];split <;> first | exact Jump.left_reach (ih _) | exact Jump.right_reach (ih _)

def seedBox : Box:=⟨5,12,3,7,13,32⟩
theorem seed_reachable : Jump.Reach seedBox:=⟨5,13,by decide,by decide⟩
def decimalScale : ℕ:=10^60


def maximumDigits : ℕ:=11130218650442154485391831137052022962234255535671450357347

theorem maximum_ceiling {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Icc (5/12:ℝ) (3/7)) : f x-x < ((maximumDigits+1:ℕ):ℝ)/decimalScale :=
  cover_valid hf true (Q:=decimalScale) (D:=maximumDigits+1) (by decide) 200 seed_reachable hx (by decide +kernel)

theorem maximum_sample {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∃ o∈Icc (5/12:ℝ) (3/7), (maximumDigits:ℝ)/decimalScale < f o-o := by
  let s : Box:=⟨854888695693180008789642486587,2007413596971496861004875371803,223298975632373036914626558473,524341241301324869765252165814,702225446138504203470079378317341209565000915517018992008951,1606938044258990275541962092341162602522202993782792835301376⟩
  have correct : indexedCell 200 702225446138504203470079378317341209565000915517018992008951=s:=by decide +kernel
  have eq:=left_sample hf (correct ▸ indexed_reachable _ _)
  change f ((854888695693180008789642486587:ℝ)/2007413596971496861004875371803)=(702225446138504203470079378317341209565000915517018992008951:ℝ)/1606938044258990275541962092341162602522202993782792835301376 at eq
  refine ⟨(854888695693180008789642486587:ℝ)/2007413596971496861004875371803,by constructor <;> norm_num,?_⟩
  rw [eq]
  norm_num [maximumDigits,decimalScale]


def depthDigits : ℕ:=11116222344644087340612705904387977875447470730691981204330

theorem depth_ceiling {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Icc (5/12:ℝ) (3/7)) : x-f x < ((depthDigits+1:ℕ):ℝ)/decimalScale :=
  cover_valid hf false (Q:=decimalScale) (D:=depthDigits+1) (by decide) 200 seed_reachable hx (by decide +kernel)

theorem depth_sample {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∃ o∈Icc (5/12:ℝ) (3/7), (depthDigits:ℝ)/decimalScale < o-f o := by
  let s : Box:=⟨416660057498956437459877502953,998006734382782908012804818621,355641604807963840903097633974,851852031979180482446004297301,326510533814975957395769144517954426032460209399696776562753,803469022129495137770981046170581301261101496891396417650688⟩
  have correct : indexedCell 199 326510533814975957395769144517954426032460209399696776562753=s:=by decide +kernel
  have eq:=left_sample hf (correct ▸ indexed_reachable _ _)
  change f ((416660057498956437459877502953:ℝ)/998006734382782908012804818621)=(326510533814975957395769144517954426032460209399696776562753:ℝ)/803469022129495137770981046170581301261101496891396417650688 at eq
  refine ⟨(416660057498956437459877502953:ℝ)/998006734382782908012804818621,by constructor <;> norm_num,?_⟩
  rw [eq]
  norm_num [depthDigits,decimalScale]


theorem seed_height_digits {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : a∈Icc (5/12:ℝ) (3/7)) (hb : b∈Icc (5/12:ℝ) (3/7))
    (lo : IsMinOn (fun t=>f t-t) (Icc (5/12:ℝ) (3/7)) a)
    (hi : IsMaxOn (fun t=>f t-t) (Icc (5/12:ℝ) (3/7)) b) :
    f b-b∈Ioo ((maximumDigits:ℝ)/decimalScale) (((maximumDigits+1:ℕ):ℝ)/decimalScale) ∧
    a-f a∈Ioo ((depthDigits:ℝ)/decimalScale) (((depthDigits+1:ℕ):ℝ)/decimalScale) := by
  obtain ⟨u,hu,lb⟩:=maximum_sample hf
  obtain ⟨v,hv,la⟩:=depth_sample hf
  have vmin : f a-a ≤ f v-v:=lo hv
  exact ⟨⟨lb.trans_le (hi hu),maximum_ceiling hf hb⟩,⟨by linarith only [vmin,la],depth_ceiling hf ha⟩⟩

#print axioms seed_height_digits
end MinkowskiSeparation.Extremum

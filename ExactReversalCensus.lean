import DetectAllCrossings
import ContactOrReversal
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter Bisection
open scoped Topology

def seedFixed (f:ℝ→ℝ):Set ℝ:={x∈Ioo (5/12) (3/7) | f x=x}
def unitFixed (f:ℝ→ℝ):Set ℝ:={x∈Icc 0 1 | f x=x}

theorem seed_subset_unit (f:ℝ→ℝ): seedFixed f⊆unitFixed f:=by
  rintro x ⟨⟨l,r⟩,fix⟩
  exact ⟨⟨by linarith,by linarith⟩,fix⟩

theorem reflected_cover {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    unitFixed f ⊆ (seedFixed f ∪ ((fun x:ℝ=>1-x) '' seedFixed f)) ∪ {0,1/2,1} := by
  rintro x ⟨⟨lo,hi⟩,fx⟩
  by_cases zero:x=0
  · simp [zero]
  by_cases one:x=1
  · simp [one]
  by_cases mid:x=1/2
  · simp [mid]
  left
  rcases lt_or_gt_of_ne mid with a|b
  · left
    exact ⟨MinkowskiSeparation.Bisection.seed_open (lower_seed hf ⟨lo.lt_of_ne (Ne.symm zero),a⟩ fx),fx⟩
  · right
    have half:1-x∈Ioo (0:ℝ) (1/2):=⟨by linarith [hi.lt_of_ne one],by linarith⟩
    have ref:f (1-x)=1-x:=by rw [hf.2.2.2.1 x ⟨lo,hi⟩,fx]
    exact ⟨1-x,⟨MinkowskiSeparation.Bisection.seed_open (lower_seed hf half ref),ref⟩,by ring⟩

theorem reflect_upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (fin:(seedFixed f).Finite):
    (unitFixed f).Finite ∧ (unitFixed f).ncard≤2*(seedFixed f).ncard+3 := by
  let L:=seedFixed f
  let R:=(fun x:ℝ=>1-x) '' L
  let T:Set ℝ:={0,1/2,1}
  have rc:R.ncard=L.ncard:=Set.ncard_image_of_injective L (fun x y (h:1-x=1-y)=>by linarith)
  have tf:T.Finite:=by simp [T]
  have three:T.ncard=3:=by norm_num [T,Set.ncard_insert_of_notMem]
  have cover:=reflected_cover hf
  have finite:((L∪R)∪T).Finite:=(fin.union (fin.image _)).union tf
  have le: (unitFixed f).ncard≤((L∪R)∪T).ncard:=Set.ncard_le_ncard cover finite
  have sum:=Set.ncard_union_le (L∪R) T
  have pair:=Set.ncard_union_le L R
  change (unitFixed f).Finite ∧ (unitFixed f).ncard≤2*L.ncard+3
  exact ⟨finite.subset cover,by omega⟩

theorem reversal_lower_card {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (fin:(unitFixed f).Finite) (k:ℕ):
    4*(reversedEdges (5+k)).card+5≤(unitFixed f).ncard := by
  obtain ⟨W,num,member⟩:=four_per_reversal hf k
  have sub:(W:Set ℝ)⊆unitFixed f:=fun _ w=>member _ w
  simpa only [Set.ncard_coe_finset,num] using Set.ncard_le_ncard sub fin

theorem census_cap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (noc:¬lowerContact f) (K:ℕ):
    ((unitFixed f).Finite ∧ (unitFixed f).ncard≤4*K+5) ↔ ∀ k:ℕ,(reversedEdges (5+k)).card≤K := by
  classical
  constructor
  · rintro ⟨finite,cap⟩ k
    have h:=reversal_lower_card hf finite k
    omega
  · intro cap
    have subsets (S:Finset ℝ) (sub:(S:Set ℝ)⊆seedFixed f):S.card≤2*K+1:=by
      have h:=detect_finite_fixed hf S (fun x hx=>sub hx) (fun x hx c=>noc ⟨x,(sub hx).1,(sub hx).2,c⟩)
      obtain ⟨k,atK⟩:=h.exists
      rw [crossing_card] at atK
      have hK:=cap k
      omega
    have finite:(seedFixed f).Finite:=by
      by_contra! inf
      obtain ⟨S,sub,size⟩:=(show (seedFixed f).Infinite from inf).exists_subset_card_eq (2*K+2)
      have :=subsets S sub
      omega
    have bound:=subsets finite.toFinset (by simp)
    obtain ⟨ff,c⟩:=reflect_upper hf finite
    rw [Set.ncard_eq_toFinset_card _ finite] at c
    exact ⟨ff,by omega⟩

theorem exact_census_eventually {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (noc:¬lowerContact f)
    (fin:(unitFixed f).Finite):∀ᶠ k:ℕ in atTop,(unitFixed f).ncard=4*(reversedEdges (5+k)).card+5 := by
  classical
  have finite:=fin.subset (seed_subset_unit f)
  have sub:(finite.toFinset:Set ℝ)⊆seedFixed f:=by simp
  have detect:=detect_finite_fixed hf finite.toFinset (fun x hx=>sub hx) (fun x hx c=>noc ⟨x,(sub hx).1,(sub hx).2,c⟩)
  filter_upwards [detect] with k h
  have lower:=reversal_lower_card hf fin k
  have upper:=(reflect_upper hf finite).2
  rw [Set.ncard_eq_toFinset_card _ finite] at upper
  rw [crossing_card] at h
  omega

#print axioms reversal_lower_card
#print axioms census_cap
#print axioms exact_census_eventually
end MinkowskiSeparation.MixedGrowth.Chords


import PascalPatterns

open Finset Filter OMA.S_mo_479618 PascalParityWindow PascalBlock PascalCover PascalDensity
open scoped Topology
namespace PascalSpacetime

/-- The second-bit rule on an even horizontal row. -/
def evolve (b : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, d => b d
  | r+1, d => xor (evolve b r d) (evolve b r (d+1))

private theorem xor_step (h x y : Bool) (a b : ℕ) (ha : a%4=residue x) (hb : b%4=residue y) :
    combine h a b % 4 = residue (xor x y) := by
  cases h <;> cases x <;> cases y <;> simp [residue,combine,Nat.dist] at * <;> omega

private theorem outside (c : ℕ × ℕ → Bool) {n j : ℕ} (h : n<j) : entry c n j=0 := by
  unfold entry
  rw [List.getD_eq_default _ _ (by rw [row_length]; omega)]

private theorem padded (c : ℕ × ℕ → Bool) (n j : ℕ) :
    entry c (n+1) (j+1) = combine (c (n+1,j+1)) (entry c n j) (entry c n (j+1)) := by
  rcases lt_trichotomy j n with h|rfl|h
  · exact entry_inner c h
  · rw [show entry c (j+1) (j+1)=1 from right_edge c _, show entry c j j=1 from right_edge c _,
        outside c (by omega : j<j+1)]
    cases c (j+1,j+1) <;> decide
  · rw [outside c (by omega : n+1<j+1),outside c h,outside c (by omega : n<j+1)]
    cases c (n+1,j+1) <;> decide

abbrev Site := ℕ × ℕ
abbrev Word (w : ℕ) := Fin w → Bool

def extend (b : Word w) (i : ℕ) := if h : i<w then b ⟨i,h⟩ else false

def baseMatch (c : ℕ × ℕ → Bool) (n j : ℕ) (b : Word w) : Prop :=
  ∀ i : Fin w, entry c n (j+i.val)%4 = residue (b i)

theorem cone (c : ℕ × ℕ → Bool) (n j : ℕ) (b : Word w) (hb : baseMatch c n j b)
    (r d : ℕ) (fits : d+r<w) :
    entry c (n+r) (j+d+r)%4 = residue (evolve (extend b) r d) := by
  induction r generalizing d with
  | zero =>
    have h := hb ⟨d,by omega⟩
    simpa [evolve,extend,show d<w by omega] using h
  | succ r ih =>
    rw [show n+(r+1)=n+r+1 by omega,show j+d+(r+1)=j+d+r+1 by omega,padded,evolve]
    apply xor_step
    · exact ih d (by omega)
    · simpa only [show j+(d+1)+r=j+d+r+1 by omega] using ih (d+1) (by omega)

private theorem residue_inj {a b : Bool} (h : residue a = residue b) : a=b := by
  cases a <;> cases b <;> simp_all [residue]

private theorem unique_base (c : ℕ × ℕ → Bool) (n j : ℕ) (a b : Word w)
    (ea : baseMatch c n j a) (eb : baseMatch c n j b) : a=b := by
  funext i
  exact residue_inj ((ea i).symm.trans (eb i))

def siteMatch (c : ℕ × ℕ → Bool) (n j : ℕ) (S : Finset Site) (v : Site → Bool) : Prop :=
  ∀ t ∈ S, entry c (n+t.1) (j+t.2+t.1)%4 = residue (v t)

def predicts (b : Word w) (S : Finset Site) (v : Site → Bool) : Prop :=
  ∀ t ∈ S, evolve (extend b) t.1 t.2 = v t

theorem matches_iff (c : ℕ × ℕ → Bool) (n j : ℕ) (S : Finset Site) (v : Site → Bool)
    (b : Word w) (hb : baseMatch c n j b) (fits : ∀ t ∈ S, t.2+t.1<w) :
    siteMatch c n j S v ↔ predicts b S v := by
  constructor
  · intro h t ht
    exact residue_inj ((cone c n j b hb _ _ (fits t ht)).symm.trans (h t ht))
  · intro h t ht
    exact (cone c n j b hb _ _ (fits t ht)).trans (congrArg residue (h t ht))

noncomputable def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

noncomputable def frequency (F : ℕ → ℕ → ℝ) (N : ℕ) := block F 0 0 N / area N

noncomputable def compatible (w : ℕ) (S : Finset Site) (v : Site → Bool) : Finset (Word w) :=
  by classical exact univ.filter (fun b => predicts b S v)

private theorem point (c : ℕ × ℕ → Bool) (n j : ℕ) (T : Finset (Word w)) :
    (∑ b ∈ T, indicator (baseMatch c n j b)) ≤ 1 := by
  classical
  simp only [indicator,sum_boole]
  exact_mod_cast (card_le_one.mpr (fun a ha b hb => unique_base c n j a b (mem_filter.mp ha).2 (mem_filter.mp hb).2))

private theorem sandwich (c : ℕ × ℕ → Bool) (S : Finset Site) (v : Site → Bool)
    (fits : ∀ t ∈ S, t.2+t.1<w) (n j : ℕ) :
    let K := compatible w S v
    let B (b : Word w) := indicator (baseMatch c n j b)
    let A := indicator (siteMatch c n j S v)
    (∑ b ∈ K, B b) ≤ A ∧ A ≤ 1-∑ b ∈ univ \ K, B b := by
  classical
  dsimp only
  have yes (b : Word w) (h : baseMatch c n j b) : siteMatch c n j S v ↔ b ∈ compatible w S v := by
    simpa [compatible] using matches_iff c n j S v b h fits
  by_cases he : siteMatch c n j S v
  · have z : (∑ b ∈ univ \ compatible w S v, indicator (baseMatch c n j b))=0 := by
      apply sum_eq_zero
      intro b hb
      exact if_neg (fun h => (mem_sdiff.mp hb).2 ((yes b h).mp he))
    simp only [indicator,if_pos he] at z ⊢
    exact ⟨point c n j _,by rw [z]; norm_num⟩
  · have z : (∑ b ∈ compatible w S v, indicator (baseMatch c n j b))=0 := by
      apply sum_eq_zero
      intro b hb
      exact if_neg (fun h => he ((yes b h).mpr hb))
    rw [show indicator (siteMatch c n j S v)=0 from if_neg he,z]
    exact ⟨le_rfl,sub_nonneg.mpr (point c n j _)⟩

private theorem frequency_partition (w : ℕ) (K : Finset (Word w)) (A : ℕ → ℕ → ℝ)
    (B : Word w → ℕ → ℕ → ℝ)
    (bounds : ∀ n j, (∑ b ∈ K, B b n j) ≤ A n j ∧ A n j ≤ 1-∑ b ∈ univ \ K, B b n j)
    (horizontal : ∀ b, Tendsto (frequency (B b)) atTop (𝓝 (1/(2:ℝ)^w))) :
    Tendsto (frequency A) atTop (𝓝 ((K.card:ℝ)/(2:ℝ)^w)) := by
  classical
  have finite (T : Finset (Word w)) :
      Tendsto (frequency (fun n j => ∑ b ∈ T, B b n j)) atTop (𝓝 ((T.card:ℝ)/(2:ℝ)^w)) := by
    have h := tendsto_finsetSum T (fun b _ => horizontal b)
    change Tendsto (fun N => block (fun n j => ∑ b ∈ T, B b n j) 0 0 N / area N) atTop _
    simp_rw [block_sum,Finset.sum_div]
    simpa only [frequency,sum_const,nsmul_eq_mul,mul_one_div] using h
  have size : ((univ : Finset (Word w)).card : ℕ) = 2^w := by simp [Word]
  have sub := card_le_card (subset_univ K)
  have ncard : 1-((univ \ K).card:ℝ)/(2:ℝ)^w = (K.card:ℝ)/(2:ℝ)^w := by
    rw [card_sdiff_of_subset (subset_univ K),Nat.cast_sub sub,size,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  have constant : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have high := constant.sub (finite (univ \ K))
  rw [ncard] at high
  apply Filter.Tendsto.squeeze' (finite K) high
  · apply Eventually.of_forall
    intro N
    exact div_le_div_of_nonneg_right
      (block_mono (fun n j => (bounds n j).1) N) (by unfold area; positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : 0 < N := by omega
    have pos : 0 < area N := by unfold area; positivity
    have h := block_mono (fun n j => (bounds n j).2) N
    change block A 0 0 N ≤ block (fun n j => 1-∑ b ∈ univ \ K, B b n j) 0 0 N at h
    have subblock (F : ℕ → ℕ → ℝ) :
        block (fun n j => 1-F n j) 0 0 N = area N - block F 0 0 N := by
      rw [← PascalResidues.block_ones]
      simp only [block,sum_sub_distrib]
    rw [subblock] at h
    change block A 0 0 N / area N ≤ 1-block _ 0 0 N/area N
    rw [← div_self pos.ne' ,← sub_div]
    exact div_le_div_of_nonneg_right h pos.le

/-- A horizontal uniform frequency law implies the empirical space-time law
of the additive binary Pascal rule. The limit is the proportion of compatible
initial words. Each site (r,d) refers to row n+r and column j+d+r. -/
theorem spacetime_frequency (c : ℕ × ℕ → Bool) (w : ℕ) (S : Finset Site) (v : Site → Bool)
    (fits : ∀ t ∈ S, t.2+t.1<w)
    (horizontal : ∀ b : Word w, Tendsto (frequency (fun n j => indicator (baseMatch c n j b)))
      atTop (𝓝 (1/(2:ℝ)^w))) :
    Tendsto (frequency (fun n j => indicator (siteMatch c n j S v))) atTop
      (𝓝 ((compatible w S v).card / (2:ℝ)^w)) := by
  exact frequency_partition w (compatible w S v) (fun n j => indicator (siteMatch c n j S v))
    (fun b n j => indicator (baseMatch c n j b)) (sandwich c S v fits) horizontal

open MeasureTheory ProbabilityTheory

private theorem base_indicator (c : ℕ × ℕ → Bool) (n j : ℕ) (b : Word w) :
    indicator (baseMatch c n j b) =
      wordIndicator (range w) (extend b) (fun d => entry c n (j+d)) := by
  classical
  have e : baseMatch c n j b ↔ ∀ i ∈ range w, entry c n (j+i)%4=residue (extend b i) := by
    constructor
    · intro h i hi
      have hi' := mem_range.mp hi
      simpa [extend,hi'] using h ⟨i,hi'⟩
    · intro h i
      simpa [extend,i.isLt] using h i.val (mem_range.mpr i.isLt)
  simp only [indicator,wordIndicator,e]

private theorem site_integrable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (n j w : ℕ)
    (S : Finset Site) (v : Site → Bool) (fits : ∀ t ∈ S, t.2+t.1<w) :
    Integrable (fun ω => indicator (siteMatch (fun i => C i ω) n j S v)) μ := by
  let N := n+w
  let J := Fin (N+1) × Fin (N+1)
  let tape (ω : Ω) (u : J) := C (u.1.val,u.2.val) ω
  let ex (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ N ∧ i.2 ≤ N then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let f (e : J → Bool) := indicator (siteMatch (ex e) n j S v)
  have mt : Measurable tape := measurable_pi_lambda _ (fun _ => hm _)
  have intf : Integrable f (μ.map tape) := .of_finite
  apply (intf.comp_aemeasurable mt.aemeasurable).congr
  refine .of_forall fun ω => congrArg indicator (propext ?_)
  have eq (t : Site) (mem : t ∈ S) :
      row (ex (tape ω)) (n+t.1) = row (fun i => C i ω) (n+t.1) := by
    apply PascalFiniteLaw.row_agrees
    intro i k le _ lt
    have bound := fits t mem
    have ni : i≤N := by dsimp [N]; omega
    simp [ex,tape,ni,show k≤N by omega]
  constructor <;> intro h t mem
  · simpa only [entry,eq t mem] using (h t mem)
  · simpa only [entry,eq t mem] using (h t mem)

/-- The expected frequency of an arbitrary finite space-time prescription
is the fraction of initial binary rows that satisfy its linear conditions. -/
theorem expected_spacetime_frequency {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (hp : 0<p) (hp' : p<1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω=true} = ENNReal.ofReal p) (w : ℕ) (S : Finset Site) (v : Site → Bool)
    (fits : ∀ t ∈ S, t.2+t.1<w) :
    Tendsto (frequency (fun n j => ∫ ω, indicator (siteMatch (fun i => C i ω) n j S v) ∂μ)) atTop
      (𝓝 ((compatible w S v).card/(2:ℝ)^w)) := by
  classical
  let K := compatible w S v
  let B (b : Word w) (n j : ℕ) (ω : Ω) := indicator (baseMatch (fun i => C i ω) n j b)
  let A (n j : ℕ) (ω : Ω) := indicator (siteMatch (fun i => C i ω) n j S v)
  have ib (b : Word w) (n j : ℕ) : Integrable (B b n j) μ := by
    simp only [B,base_indicator]
    exact PascalResidues.integrable_row μ C hm n
      (fun l => wordIndicator (range w) (extend b) (fun i => l.getD (j+i) 0))
  apply frequency_partition w K _ (fun b n j => ∫ ω, B b n j ω ∂μ)
  · intro n j
    have ia := site_integrable μ C hm n j w S v fits
    have sums (T : Finset (Word w)) := integrable_finsetSum T (fun b _ => ib b n j)
    have lo := integral_mono (sums K) ia (fun ω => (sandwich (fun i => C i ω) S v fits n j).1)
    have up := integral_mono ia ((integrable_const (1:ℝ)).sub (sums (univ \ K)))
      (fun ω => (sandwich (fun i => C i ω) S v fits n j).2)
    change _ ≤ ∫ ω, 1-∑ b ∈ univ \ K, B b n j ω ∂μ at up
    rw [integral_sub (integrable_const _) (sums _),integral_const,probReal_univ,one_smul] at up
    simp only [integral_finsetSum _ (fun b _ => ib b n j)] at lo up
    exact ⟨lo,up⟩
  · intro b
    have e := word_frequency μ p hp hp' C hm hi h (range w) (extend b)
    change Tendsto (fun N => block (fun n j => ∫ ω, B b n j ω ∂μ) 0 0 N/area N) atTop _
    simp only [B,base_indicator]
    change Tendsto (fun N => block (wordProb μ C (range w) (extend b)) 0 0 N/area N) atTop _
    simpa only [card_range] using e

#print axioms spacetime_frequency
#print axioms expected_spacetime_frequency
end PascalSpacetime

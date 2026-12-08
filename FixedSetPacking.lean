import FixedGapWeights
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set

theorem merge_fixed_counts {m n:ℕ} {x y t:ℝ} (hx:0≤x) (hy:0≤y) (ht:1≤t)
    (span:x+y≤fixedShrink*t)
    (cm:m≤1 ∨ (m:ℝ)≤64*x^fixedExponent) (cn:n≤1 ∨ (n:ℝ)≤64*y^fixedExponent):
    (m:ℝ)+n≤64*t^fixedExponent:=by
  have w:1≤t^fixedExponent:=Real.one_le_rpow ht (by norm_num [fixedExponent])
  rcases cm with cm|cm <;> rcases cn with cn|cn
  · have M:(m:ℝ)≤1:=by exact_mod_cast cm
    have N:(n:ℝ)≤1:=by exact_mod_cast cn
    linarith only [M,N,w]
  · have M:(m:ℝ)≤1:=by exact_mod_cast cm
    linarith only [M,cn,singleton_weight hy ht (show y≤fixedShrink*t by linarith only [hx,span])]
  · have N:(n:ℝ)≤1:=by exact_mod_cast cn
    linarith only [N,cm,singleton_weight hx ht (show x≤fixedShrink*t by linarith only [hy,span])]
  · linarith only [cm,cn,split_weights hx hy (show 0≤t by linarith only [ht]) span]

theorem fixed_packing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {δ:ℝ} (dp:0<δ) (S:Finset ℝ):
    ∀ {a b:ℝ},(∀ x∈S,x∈Icc (0:ℝ) 1 ∧ f x=x) → (∀ x∈S,∀ y∈S,x < y → δ≤y-x) →
      (∀ x∈S,x∈Icc a b) → 1 < S.card → (S.card:ℝ)≤64*((b-a)/δ)^fixedExponent:=by
  classical
  induction S using Finset.strongInductionOn with | _ S ih
  intro a b pts sep box large
  have ne:S.Nonempty:=Finset.card_pos.mp (by omega)
  let x:=S.min' ne
  let y:=S.max' ne
  have xin:x∈S:=S.min'_mem ne
  have yin:y∈S:=S.max'_mem ne
  have xy:x < y:=S.min'_lt_max'_of_card large
  have range_ (z:ℝ) (hz:z∈S):z∈Icc x y:=⟨S.min'_le z hz,S.le_max' z hz⟩
  obtain ⟨l,u,wl,wu,fl,fu,gap,split⟩:=fixed_gap_split hf (pts x xin).1 (pts y yin).1 xy.le (pts x xin).2 (pts y yin).2
  have lu:l < u:=by linarith only [gap,xy]
  let L:=S.filter fun z=>z≤l
  let R:=S.filter fun z=>u≤z
  have ls:L⊆S:=Finset.filter_subset _ _
  have rs:R⊆S:=Finset.filter_subset _ _
  have strictL:L ⊂ S:= (Finset.ssubset_iff_of_subset ls).mpr ⟨y,yin,fun h=>not_le_of_gt (lu.trans_le wu.2) (Finset.mem_filter.mp h).2⟩
  have strictR:R ⊂ S:= (Finset.ssubset_iff_of_subset rs).mpr ⟨x,xin,fun h=>not_le_of_gt (wl.1.trans_lt lu) (Finset.mem_filter.mp h).2⟩
  have disjoint_:Disjoint L R:=Finset.disjoint_left.mpr (fun _ h k=>not_le_of_gt lu ((Finset.mem_filter.mp k).2.trans (Finset.mem_filter.mp h).2))
  have union_:L∪R=S:=by
    ext z;constructor
    · intro w;exact (Finset.mem_union.mp w).elim (fun h=>ls h) (fun h=>rs h)
    · intro w;rcases split z (range_ z w) (pts z w).2 with left|right
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨w,left⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨w,right⟩))
  have count:S.card=L.card+R.card:=by rw [←Finset.card_union_of_disjoint disjoint_,union_]
  have lc:L.card≤1 ∨ (L.card:ℝ)≤64*((l-x)/δ)^fixedExponent:=by
    by_cases small:L.card≤1
    · exact Or.inl small
    · exact Or.inr (ih L strictL (fun _ hz=>pts _ (ls hz)) (fun _ hz _ ht=>sep _ (ls hz) _ (ls ht))
        (fun z hz=>⟨(range_ z (ls hz)).1,(Finset.mem_filter.mp hz).2⟩) (by omega))
  have rc:R.card≤1 ∨ (R.card:ℝ)≤64*((y-u)/δ)^fixedExponent:=by
    by_cases small:R.card≤1
    · exact Or.inl small
    · exact Or.inr (ih R strictR (fun _ hz=>pts _ (rs hz)) (fun _ hz _ ht=>sep _ (rs hz) _ (rs ht))
        (fun z hz=>⟨(Finset.mem_filter.mp hz).2,(range_ z (rs hz)).2⟩) (by omega))
  have normspan:(l-x)/δ+(y-u)/δ≤fixedShrink*((y-x)/δ):=by
    rw [←add_div,show fixedShrink*((y-x)/δ)=(fixedShrink*(y-x))/δ by ring]
    exact div_le_div_of_nonneg_right (by dsimp [fixedShrink];linarith only [gap]) dp.le
  have both:=merge_fixed_counts (div_nonneg (sub_nonneg.mpr wl.1) dp.le) (div_nonneg (sub_nonneg.mpr wu.2) dp.le)
    ((one_le_div dp).mpr (sep x xin y yin xy)) normspan lc rc
  rw [count,Nat.cast_add]
  apply both.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr xy.le) dp.le) _ (by norm_num [fixedExponent])
  exact div_le_div_of_nonneg_right (by linarith only [(box x xin).1,(box y yin).2]) dp.le

#print axioms merge_fixed_counts
#print axioms fixed_packing
end MinkowskiSeparation.MixedGrowth.Chords


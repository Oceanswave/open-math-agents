import Pascal199Bias

namespace Pascal199Rows
open Pascal199Observable Pascal199Bias PascalFlux OMA.S_mo_479618
open MeasureTheory ProbabilityTheory

noncomputable def triple (f : ℝ → ℝ → ℝ → ℝ) (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℝ :=
  f (cell c n (j-2)) (cell c n (j-1)) (cell c n j)

noncomputable def E := triple (observable false)

noncomputable def G (c : ℕ × ℕ → Bool) (n : ℕ) (j : ℤ) : ℝ :=
  parentValue (cell c n (j-3)) (cell c n (j-2)) (cell c n (j-1)) (cell c n j)

noncomputable def energy (c : ℕ × ℕ → Bool) (n : ℕ) := ∑ j ∈ Finset.range (n+3), E c n j

theorem zero_obs (b : Bool) : observable b 0 0 0 = 0 := by
  cases b <;> norm_num [observable,features]

theorem endpoints (f : ℝ → ℝ → ℝ → ℝ) (hf : f 0 0 0 = 0) (c : ℕ × ℕ → Bool) (n : ℕ) :
    triple f c n (-1) = 0 ∧ triple f c n (n+3) = 0 := by
  constructor
  · norm_num [triple,cell_neg,hf]
  · dsimp only [triple]
    rw [cell_above _ _ _ (by omega),cell_above _ _ _ (by omega),cell_above _ _ _ (by omega)]
    simpa using hf

theorem sum_parent (c : ℕ × ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.range (n+4), G c n j) = 2*energy c n := by
  let f (x y z : ℝ) := observable false x y z + 2*observable true x y z
  let H := triple f c n
  have hend := endpoints f (by simp [f,zero_obs]) c n
  have eend := (endpoints (observable false) (zero_obs _) c n).2
  have step (j : ℕ) : G c n j = 2*E c n j + (H ((j:ℤ)-1)-H j) := by
    simp only [G,E,H,triple,f,parentValue,show (j:ℤ)-1-2=j-3 by ring,show (j:ℤ)-1-1=j-2 by ring]
    ring
  have tel (k : ℕ) : (∑ j ∈ Finset.range k, (H ((j:ℤ)-1)-H j)) = H (-1)-H ((k:ℤ)-1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; simp
  simp only [step,Finset.sum_add_distrib,← Finset.mul_sum,tel]
  have h1 : H (-1)=0 := hend.1
  have h2 : H (↑(n+4)-1)=0 := by
    rw [show (↑(n+4):ℤ)-1=(n:ℤ)+3 by omega]
    exact hend.2
  have e2 : E c n (↑(n+3))=0 := by simpa [E] using eend
  rw [h1,h2,sub_self,add_zero,show n+4=(n+3)+1 by omega,Finset.sum_range_succ,e2,add_zero]
  rfl

open PascalExpectation in
theorem test {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (n : ℕ) (j : ℤ) :
    Integrable (fun ω => E (fun i => C i ω) n j) μ ∧ Integrable (fun ω => G (fun i => C i ω) n j) μ :=
  ⟨row_test μ C hm n (fun x => observable false (x (j-2)) (x (j-1)) (x j)),
   row_test μ C hm n (fun x => parentValue (x (j-3)) (x (j-2)) (x (j-1)) (x j))⟩

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : ℕ × ℕ → Ω → Bool)
open PascalExpectation OMA.R_mo_479618_R1

theorem local_expected (hc : Controls) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) (j : ℤ) :
    (10001/20000:ℝ)*(∫ ω, G (fun i => C i ω) n j ∂μ) ≤ ∫ ω, E (fun i => C i ω) (n+1) j ∂μ := by
  let fresh : Fin 3 → ℕ × ℕ := ![(n+1,ticket n (j-2)),(n+1,ticket n (j-1)),(n+1,ticket n j)]
  let index : Hist n ⊕ Fin 3 → ℕ × ℕ := Sum.elim loc fresh
  have hinj (a b : ℤ) (h : a < b) (hg : b ≤ a+2) : ticket n a ≠ ticket n b := by
    unfold ticket; split_ifs <;> omega
  have h01 := hinj (j-2) (j-1) (by omega) (by omega)
  have h02 := hinj (j-2) j (by omega) (by omega)
  have h12 := hinj (j-1) j (by omega) (by omega)
  have inj : Function.Injective index := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))
      | inr y => have hh := congrArg Prod.fst he; fin_cases y <;> simp [index,fresh,loc] at hh <;> omega
    | inr x =>
      cases y with
      | inl y => have hh := congrArg Prod.fst he; fin_cases x <;> simp [index,fresh,loc] at hh <;> omega
      | inr y => fin_cases x <;> fin_cases y <;> first | rfl | (simp [index,fresh,h01,h02,h12,h01.symm,h02.symm,h12.symm] at he)
  let D (e : Hist n → Bool) (t : Fin 3 → Bool) :=
    let a := cell (extend e) n (j-3)
    let b := cell (extend e) n (j-2)
    let c := cell (extend e) n (j-1)
    let d := cell (extend e) n j
    (observable false (combine (t 0) a b) (combine (t 1) b c) (combine (t 2) c d) : ℝ) -
      (10001/20000:ℝ)*parentValue a b c d
  have hv := past_future_nonneg μ p (by linarith) hp' (fun i => C (index i))
    (fun i => hm _) (hi.precomp inj) (fun i => h _) D (fun e => cube hc p hp hp' _ _ _ _)
  have hid (ω : Ω) : D (fun k => C (index (.inl k)) ω) (fun k => C (index (.inr k)) ω) =
      E (fun i => C i ω) (n+1) j - (10001/20000:ℝ)*G (fun i => C i ω) n j := by
    simp only [D,index,Sum.elim_inl,Sum.elim_inr,cell_id (fun i => C i ω) n,fresh,E,G,triple,
      ticket_succ _ n,show j-2-1=j-3 by ring,show j-1-1=j-2 by ring]
    rfl
  simp_rw [hid] at hv
  rw [integral_sub (test μ C hm _ _).1 ((test μ C hm _ _).2.const_mul _),integral_const_mul,sub_nonneg] at hv
  exact hv

noncomputable def expectedEnergy (n : ℕ) := ∫ ω, energy (fun i => C i ω) n ∂μ

theorem energy_rec (hc : Controls) (hp : 199/1000 ≤ p) (hp' : p ≤ 1)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (n : ℕ) :
    (10001/10000:ℝ)*expectedEnergy μ C n ≤ expectedEnergy μ C (n+1) := by
  have hv := Finset.sum_le_sum (s:=Finset.range (n+4)) (fun (j : ℕ) _ =>
    local_expected μ p C hc hp hp' hm hi h n (j:ℤ))
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun (j : ℕ) _ => (test μ C hm n (j:ℤ)).2),
    ← integral_finsetSum _ (fun (j : ℕ) _ => (test μ C hm (n+1) (j:ℤ)).1)] at hv
  simp_rw [Pascal199Rows.sum_parent,integral_const_mul] at hv
  change (10001/20000:ℝ)*(2*expectedEnergy μ C n) ≤ expectedEnergy μ C (n+1) at hv
  linarith

end Pascal199Rows

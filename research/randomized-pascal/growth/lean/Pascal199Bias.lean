import Pascal199Observable

namespace Pascal199Bias
open Pascal199Observable PascalForms PascalCone
open PascalMasks PascalBias OMA.S_mo_479618

/-- Each ordered cone and each of the four mixtures has a nonnegative surplus. -/
def Controls : Prop := ∀ (i : Fin 24) (k : Fin 4) (t : RVec), (∀ j, 0 ≤ t j) →
    0 ≤ eval (raw (PascalData.ranks i) k) t

noncomputable def outcomeValue (x : IVec) (m : ℕ) :=
  observable false (gate (headBit m 0) (x 0) (x 1)) (gate (headBit m 1) (x 1) (x 2))
    (gate (headBit m 2) (x 2) (x 3))

theorem cast_value (a t : IVec) :
    value a (fun j => (t j:ℝ)) = (PascalSupport.dot t a : ℝ) := by
  simp only [value,PascalSupport.dot,Int.cast_sum,Int.cast_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem child_eq (rank : Fin 4 → ℕ) (m : ℕ) (t : IVec) (ht : ∀ j, 0 ≤ t j)
    (x : IVec) (hx : ∀ j, PascalSupport.dot t (level (rank j)) = x j) :
    eval (child rank m) (fun j => (t j:ℝ)) = outcomeValue x m := by
  simp only [child,eval_observe,cast_value,dot_gate _ _ _ _ ht,hx,outcomeValue]

theorem children_eq (rank : Fin 4 → ℕ) (k : ℕ) (ms : List ℕ) (t : IVec) (ht : ∀ j, 0 ≤ t j)
    (x : IVec) (hx : ∀ j, PascalSupport.dot t (level (rank j)) = x j) :
    eval (children rank k ms) (fun j => (t j:ℝ)) =
    (ms.map fun m => (20000:ℝ)*weights k m*outcomeValue x m).sum := by
  induction ms with
  | nil => simp [children,eval,zero,value,termsValue]
  | cons m ms ih =>
    by_cases hz : weights k m = 0
    · simp [children,hz,ih]
    · simp only [children,hz,if_false,eval_add,eval_scale,child_eq _ _ _ ht _ hx,ih,
        Int.cast_mul,Int.cast_ofNat,List.map_cons,List.sum_cons]

theorem ctrl_bound (hc : Controls) (x : IVec) (hx : ∀ j, 0 ≤ x j) (k : Fin 4) :
    (30003000000000:ℝ)*parentValue (x 0) (x 1) (x 2) (x 3) ≤
      20000*∑ m : Fin 8, (weights k m:ℝ)*outcomeValue x m := by
  obtain ⟨i,t,ht,he⟩ := PascalOrder.ordered x hx
  have bound := hc i k (fun j => (t j:ℝ)) (fun j => by exact_mod_cast ht j)
  simp only [raw,eval_add,eval_scale,eval_parent,cast_value,he,children_eq _ _ _ t ht x he] at bound
  have convertSum : ((List.range 8).map (fun m => (20000:ℝ)*weights k m*outcomeValue x m)).sum =
      20000*∑ m : Fin 8, (weights k m:ℝ)*outcomeValue x m := by
    have eqsum (g : ℕ → ℝ) (n : ℕ) : ((List.range n).map g).sum = ∑ m ∈ Finset.range n, g m := by
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
    rw [eqsum,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [convertSum] at bound
  push_cast at bound
  linarith

theorem mix_weight (t : ℝ) (m : Fin 8) :
    outcome (t+(1-t)*(199/1000)) m = ∑ i : Fin 4, PascalBias.mix t i*((weights i m:ℝ)/3000000000) := by
  fin_cases m <;> norm_num [Fin.sum_univ_four,PascalBias.mix,weights,Nat.choose,outcome,headBit] <;> ring

theorem local_gate (hc : Controls) (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1) (x : IVec) (hx : ∀ j, 0 ≤ x j) :
    (10001/20000:ℝ)*parentValue (x 0) (x 1) (x 2) (x 3) ≤
      ∑ m : Fin 8, outcome p m * outcomeValue x m := by
  let t := (1000*p-199)/801
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1 := by dsimp [t]; linarith
  have hm (i : Fin 4) : 0 ≤ PascalBias.mix t i := by unfold PascalBias.mix; positivity
  have idp : p = t+(1-t)*(199/1000) := by dsimp [t]; ring
  let P := (10001/20000:ℝ)*parentValue (x 0) (x 1) (x 2) (x 3)
  have hb (i : Fin 4) : P ≤ ∑ m : Fin 8, ((weights i m:ℝ)/3000000000)*outcomeValue x m := by
    simp only [P,div_mul_eq_mul_div,← Finset.sum_div]
    linarith only [ctrl_bound hc x hx i]
  calc
    P = ∑ i : Fin 4, PascalBias.mix t i*P := by rw [← Finset.sum_mul,mix_total,one_mul]
    _ ≤ ∑ i : Fin 4, PascalBias.mix t i * ∑ m : Fin 8, ((weights i m:ℝ)/3000000000)*outcomeValue x m :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hm i))
    _ = _ := by
      simp only [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm,idp]
      simp only [mix_weight,Finset.sum_mul]

theorem cube (hc : Controls) (p : ℝ) (hp : 199/1000 ≤ p) (hp' : p ≤ 1) (a b c d : ℕ) :
    0 ≤ ∑ v : Fin 3 → Bool, (∏ i, if v i then p else 1-p) *
      (observable false (combine (v 0) a b) (combine (v 1) b c) (combine (v 2) c d) -
        (10001/20000:ℝ)*parentValue a b c d) := by
  let x : IVec := ![a,b,c,d]
  have hx : ∀ j, 0 ≤ x j := by intro j; fin_cases j <;> exact Int.natCast_nonneg _
  have h := local_gate hc p hp hp' x hx
  rw [← cube_eq p (fun i j k => observable false (combine i a b) (combine j b c) (combine k c d) -
    (10001/20000:ℝ)*parentValue a b c d)]
  have hmass : ∑ m : Fin 8, outcome p m = 1 := by
    norm_num [Fin.sum_univ_succ,outcome,headBit]; ring
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hmass,one_mul,sub_nonneg]
  have e0 : x 0 = (a:ℤ) := rfl
  have e1 : x 1 = (b:ℤ) := rfl
  have e2 : x 2 = (c:ℤ) := rfl
  have e3 : x 3 = (d:ℤ) := rfl
  simpa only [outcomeValue,e0,e1,e2,e3,gate_nat,Int.cast_natCast] using h

end Pascal199Bias

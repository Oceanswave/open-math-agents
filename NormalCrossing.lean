import RareDigits
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Filter OMA.S_oeis_a048820
open scoped Topology

noncomputable def base64Count (y : ℝ) (m i : ℕ) :=
  (digits m ⌊(64:ℝ)^m*y⌋₊).count i

theorem count_prefix (y : ℝ) (n i : ℕ) :
    wordFrequency y n i=base64Count y (n/6) i := by
  unfold wordFrequency base64Count indexAt
  rw [←Nat.floor_div_natCast]
  have split : 6*(n/6)+n%6=n := Nat.div_add_mod n 6
  have powers : (2:ℝ)^n=(64:ℝ)^(n/6)*2^(n%6) := by
    conv_lhs => rw [←split,pow_add,pow_mul]
    norm_num
  push_cast
  rw [powers]
  have cancel : ∀ a b : ℝ,0<b → a*b*y/b=a*y := by intro a b p;field_simp
  rw [cancel _ _ (by positivity)]

/-- Equal limiting frequencies of the 64 digits in the ordinary base-64 prefix. -/
def SimplyNormal64 (y : ℝ) : Prop := ∀ i : Fin 64,
  Tendsto (fun m : ℕ=>(base64Count y m i:ℝ)/m) atTop (𝓝 (1/64:ℝ))

theorem abnormal_crossing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (xy : x<y)
    (cx : f x=curve x) (cy : f y=curve y) :
    ∃ z∈Icc (24/55:ℝ) (7/16), f z=curve z ∧ ¬SimplyNormal64 (curve z) := by
  obtain ⟨z,hz,eq,i,low⟩:=recurring_rare_word hf hx hy xy cx cy
  refine ⟨z,hz,eq,?_⟩
  intro normal
  obtain ⟨m,hm⟩:=eventually_atTop.mp ((normal i).eventually_const_lt (show (1/66:ℝ)<1/64 by norm_num))
  obtain ⟨n,late,bad⟩:=low (6*(m+1))
  rw [count_prefix] at bad
  have size : m≤n/6 := by omega
  have pos : 0<(n/6:ℕ) := by omega
  have freq := hm (n/6) size
  have prod : 66*base64Count (curve z) (n/6) i ≤ n/6 := by omega
  have cast : (66:ℝ)*(base64Count (curve z) (n/6) i:ℝ)≤((n/6:ℕ):ℝ) := by exact_mod_cast prod
  have upper : (base64Count (curve z) (n/6) i:ℝ)/((n/6:ℕ):ℝ)≤1/66 := by
    apply (div_le_iff₀ (by exact_mod_cast pos)).mpr
    linarith
  exact (not_lt_of_ge upper) freq
end MinkowskiLocalSlopes.Mesh.Blocks


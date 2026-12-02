import OMAReductions.R_opg_erdos_szekeres_conjecture_R2
import Mathlib

/-! Rounding a finite real point configuration on a sufficiently fine grid
preserves pairwise distinctions and the sign of every nonzero oriented area.
Barycentric coordinates carry triangle containment across the grid map.
The inverse on the finite image therefore transfers convex quadrilaterals
back to the original configuration. -/

namespace LatticeRealization
open OMA.S_opg_erdos_szekeres_conjecture
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def orient (a b c : Plane) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

private theorem formula (a b c : Plane) :
    orient a b c = (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0) := rfl

/-- A point in the three closed edge half-planes is a convex combination
with coefficients given by the three signed subtriangle areas. -/
theorem in_triangle {a b c p : Plane} (nz : orient a b c ≠ 0)
    (h₁ : 0 ≤ orient a b c * orient b c p)
    (h₂ : 0 ≤ orient a b c * orient c a p)
    (h₃ : 0 ≤ orient a b c * orient a b p) :
    p ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
  let weights : Fin 3 → ℝ := ![orient b c p / orient a b c,
    orient c a p / orient a b c,orient a b p / orient a b c]
  let pts : Fin 3 → Plane := ![a,b,c]
  have nonneg (u : ℝ) (h : 0 ≤ orient a b c * u) : 0 ≤ u / orient a b c := by
    rcases lt_or_gt_of_ne nz with neg | pos
    · exact div_nonneg_of_nonpos (nonpos_of_mul_nonneg_right h neg) neg.le
    · exact div_nonneg (nonneg_of_mul_nonneg_right h pos) pos.le
  have h₀ (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) : 0 ≤ weights i := by
    fin_cases i <;> first | exact nonneg _ h₁ | exact nonneg _ h₂ | exact nonneg _ h₃
  have hsum : ∑ i, weights i = 1 := by
    simp [Fin.sum_univ_three,weights]
    field_simp [nz]
    unfold orient
    ring
  have hmem (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      pts i ∈ convexHull ℝ ({a,b,c} : Set Plane) := by
    apply subset_convexHull
    fin_cases i <;> simp [pts]
  have eq : ∑ i, weights i • pts i = p := by
    rw [Fin.sum_univ_three]
    ext j
    change orient b c p / orient a b c * a j + orient c a p / orient a b c * b j +
      orient a b p / orient a b c * c j = p j
    fin_cases j
    · change orient b c p / orient a b c * a 0 + orient c a p / orient a b c * b 0 +
        orient a b p / orient a b c * c 0 = p 0
      field_simp [nz]
      unfold orient
      ring
    · change orient b c p / orient a b c * a 1 + orient c a p / orient a b c * b 1 +
        orient a b p / orient a b c * c 1 = p 1
      field_simp [nz]
      unfold orient
      ring
  exact eq ▸ (convex_convexHull ℝ _).sum_mem h₀ hsum hmem

open Filter Topology
noncomputable def grid (n : ℕ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i ↦ (⌊((n:ℝ)+1)*x i⌋ : ℤ))
noncomputable def approx (n : ℕ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i ↦ grid n x i / ((n:ℝ)+1))

theorem coord_limit (x : Plane) (i : Fin 2) :
    Tendsto (fun n ↦ approx n x i) atTop (𝓝 (x i)) := by
  have lo : Tendsto (fun n : ℕ ↦ x i - 1 / ((n:ℝ)+1)) atTop (𝓝 (x i)) := by
    simpa using (tendsto_const_nhds (x := x i) (f := atTop)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
  · intro n
    change x i - 1/((n:ℝ)+1) ≤ (⌊((n:ℝ)+1)*x i⌋ : ℝ) / ((n:ℝ)+1)
    have h := Int.lt_floor_add_one (((n:ℝ)+1)*x i)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [sub_mul,div_mul_cancel₀ _ (by positivity)]
    nlinarith
  · intro n
    change (⌊((n:ℝ)+1)*x i⌋ : ℝ) / ((n:ℝ)+1) ≤ x i
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using Int.floor_le (((n:ℝ)+1)*x i))

theorem det_limit (a b c : Plane) :
    Tendsto (fun n ↦ orient (approx n a) (approx n b) (approx n c)) atTop (𝓝 (orient a b c)) := by
  unfold orient
  exact (((coord_limit b 0).sub (coord_limit a 0)).mul ((coord_limit c 1).sub (coord_limit a 1))).sub
    (((coord_limit b 1).sub (coord_limit a 1)).mul ((coord_limit c 0).sub (coord_limit a 0)))

theorem collinear_zero {a b c : Plane} (h : Collinear ℝ ({a,b,c} : Set Plane)) : orient a b c = 0 := by
  obtain ⟨x,v,line⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨s,hs⟩ := line a (by simp)
  obtain ⟨t,ht⟩ := line b (by simp)
  obtain ⟨u,hu⟩ := line c (by simp)
  rw [hs,ht,hu]
  change (t*v 0+x 0-(s*v 0+x 0))*(u*v 1+x 1-(s*v 1+x 1)) -
    (t*v 1+x 1-(s*v 1+x 1))*(u*v 0+x 0-(s*v 0+x 0)) = 0
  ring

/-- All pair inequalities and all nonzero oriented triple signs stabilize
simultaneously, including for configurations of cardinality below three. -/
theorem grid_stabilizes (S : Finset Plane) :
    ∃ n, Set.InjOn (grid n) S ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, orient a b c ≠ 0 →
      0 < orient a b c * orient (grid n a) (grid n b) (grid n c) := by
  have pair (a b : Plane) : ∀ᶠ n : ℕ in atTop, a ≠ b → grid n a ≠ grid n b := by
    by_cases eq : a=b
    · simp [eq]
    have diff : ∃ j, a j ≠ b j := by contrapose! eq; ext i; exact eq i
    obtain ⟨j,dj⟩ := diff
    have lim := (coord_limit a j).sub (coord_limit b j)
    have ev := lim.eventually_ne (sub_ne_zero.mpr dj)
    filter_upwards [ev] with n hn _ same
    apply hn
    change grid n a j / ((n:ℝ)+1) - grid n b j / ((n:ℝ)+1) = 0
    rw [same,sub_self]
  have tri (a b c : Plane) : ∀ᶠ n : ℕ in atTop, orient a b c ≠ 0 →
      0 < orient a b c * orient (grid n a) (grid n b) (grid n c) := by
    by_cases z : orient a b c = 0
    · simp [z]
    have lim := (det_limit a b c).const_mul (orient a b c)
    have ev := lim.eventually_const_lt (mul_self_pos.mpr z)
    filter_upwards [ev] with n hn _
    have pos : (0:ℝ) < (n:ℝ)+1 := by positivity
    have scale : orient (approx n a) (approx n b) (approx n c) =
        orient (grid n a) (grid n b) (grid n c) / ((n:ℝ)+1)^2 := by
      unfold orient
      change (_ / _ - _ / _) * (_ / _ - _ / _) - (_ / _ - _ / _) * (_ / _ - _ / _) = _
      field_simp
    change 0 < orient a b c * orient (approx n a) (approx n b) (approx n c) at hn
    rw [scale,← mul_div_assoc] at hn
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos pos)).mp hn
  have both : ∀ᶠ n : ℕ in atTop,
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → grid n a ≠ grid n b) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, orient a b c ≠ 0 →
        0 < orient a b c * orient (grid n a) (grid n b) (grid n c)) := by
    apply Filter.Eventually.and
    · simp only [Filter.eventually_all_finset]
      exact fun a _ b _ ↦ pair a b
    · simp only [Filter.eventually_all_finset]
      exact fun a _ b _ c _ ↦ tri a b c
  obtain ⟨n,hp,ht⟩ := both.exists
  exact ⟨n,fun a ha b hb he ↦ by_contra (fun h ↦ hp a ha b hb h he),ht⟩

private theorem signs_transfer {a b c d : ℝ} (ab : 0 ≤ a*b) (ac : 0 < a*c) (bd : 0 < b*d) :
    0 ≤ c*d := by
  by_contra! neg
  have lhs := mul_pos ac bd
  have rhs := mul_nonpos_of_nonneg_of_nonpos ab neg.le
  nlinarith only [lhs,rhs]

private theorem triangle_rotate (a b c : Plane) :
    ({a,b,c} : Set Plane) = {b,c,a} := by ext w; simp; tauto

theorem triangle_preserved {S : Finset Plane} (gp : IsGeneralPosition S) (g : Plane → Plane)
    (sgn : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, orient a b c ≠ 0 → 0 < orient a b c * orient (g a) (g b) (g c))
    {a b c p : Plane} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c)
    (inside : p ∈ convexHull ℝ ({a,b,c} : Set Plane)) :
    g p ∈ convexHull ℝ ({g a,g b,g c} : Set Plane) := by
  have sg {x y z : Plane} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) := sgn x hx y hy z hz ((OMA.R_opg_erdos_szekeres_conjecture_R2.orient_ne formula) xy (gp x hx y hy z hz xy yz xz))
  have base := sg ha hb hc ab bc ac
  apply in_triangle (right_ne_zero_of_mul (ne_of_gt base))
  · rw [triangle_rotate a b c] at inside
    have hh := (OMA.R_opg_erdos_szekeres_conjecture_R2.same_side formula) inside
    rw [(OMA.R_opg_erdos_szekeres_conjecture_R2.orient_cycle formula) a b c] at hh
    exact signs_transfer hh base (sg hb hc hp bc pc.symm pb.symm)
  · rw [triangle_rotate a b c,triangle_rotate b c a] at inside
    have hh := (OMA.R_opg_erdos_szekeres_conjecture_R2.same_side formula) inside
    rw [(OMA.R_opg_erdos_szekeres_conjecture_R2.orient_cycle formula) b c a,(OMA.R_opg_erdos_szekeres_conjecture_R2.orient_cycle formula) a b c] at hh
    exact signs_transfer hh base (sg hc ha hp ac.symm pa.symm pc.symm)
  · exact signs_transfer ((OMA.R_opg_erdos_szekeres_conjecture_R2.same_side formula) inside) base (sg ha hb hp ab pb.symm pa.symm)

theorem realize : ∀ S : Finset Plane, IsGeneralPosition S →
  ∃ Z : Finset Plane, Z.card = S.card ∧ IsGeneralPosition Z ∧
    (∀ x ∈ Z, ∀ i, ∃ k : ℤ, x i = k) ∧
    ∃ f : Plane → Plane, Set.InjOn f Z ∧ (∀ z ∈ Z, f z ∈ S) ∧
      ∀ U ⊆ Z, U.card = 4 → InConvexPosition U → InConvexPosition (U.image f) := by
  classical
  intro S gp
  obtain ⟨n,inj,sgn⟩ := grid_stabilizes S
  let g := grid n
  let Z := S.image g
  let f := Function.invFunOn g (S : Set Plane)
  have left {x : Plane} (hx : x ∈ S) : f (g x) = x := inj.leftInvOn_invFunOn hx
  have inverse {z : Plane} (hz : z ∈ Z) : f z ∈ S ∧ g (f z) = z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(left hx).symm ▸ hx,congrArg g (left hx)⟩
  have injf : Set.InjOn f Z := by
    intro a ha b hb eq
    rw [← (inverse ha).2,← (inverse hb).2,eq]
  refine ⟨Z,Finset.card_image_of_injOn inj,?_,?_,f,injf,fun _ hz ↦ (inverse hz).1,?_⟩
  · intro a ha b hb c hc ab bc ac col
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    have xy := mt (congrArg g) ab
    have yz := mt (congrArg g) bc
    have xz := mt (congrArg g) ac
    have pos := sgn x hx y hy z hz ((OMA.R_opg_erdos_szekeres_conjecture_R2.orient_ne formula) xy (gp x hx y hy z hz xy yz xz))
    change 0 < orient x y z * orient (g x) (g y) (g z) at pos
    simp [collinear_zero col] at pos
  · intro z hz i
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨_,rfl⟩
  · intro U sub hcard cv
    let T := U.image f
    have count : T.card = 4 := (Finset.card_image_of_injOn (injf.mono sub)).trans hcard
    have back {x : Plane} (hx : x ∈ T) : x ∈ S ∧ g x ∈ U := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      have h := inverse (sub hz)
      exact ⟨h.1,h.2.symm ▸ hz⟩
    intro p hp inside
    change p ∈ T at hp
    change p ∈ convexHull ℝ (↑(T.erase p) : Set Plane) at inside
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp (show (T.erase p).card = 3 by
      rw [Finset.card_erase_of_mem hp,count])
    have ha : a ∈ T.erase p := by rw [eq]; simp
    have hb : b ∈ T.erase p := by rw [eq]; simp
    have hc : c ∈ T.erase p := by rw [eq]; simp
    have A := back (Finset.mem_of_mem_erase ha)
    have B := back (Finset.mem_of_mem_erase hb)
    have C := back (Finset.mem_of_mem_erase hc)
    have P := back hp
    have pa := (Finset.ne_of_mem_erase ha).symm
    have pb := (Finset.ne_of_mem_erase hb).symm
    have pc := (Finset.ne_of_mem_erase hc).symm
    rw [eq] at inside
    have result := triangle_preserved gp g sgn A.1 B.1 C.1 P.1 ab bc ac pa pb pc (by simpa using inside)
    apply cv (g p) P.2
    apply convexHull_mono (t := (↑(U.erase (g p)) : Set Plane)) _ result
    rintro x (rfl|rfl|hx)
    · exact Finset.mem_erase.mpr ⟨fun eq ↦ pa (inj A.1 P.1 eq).symm,A.2⟩
    · exact Finset.mem_erase.mpr ⟨fun eq ↦ pb (inj B.1 P.1 eq).symm,B.2⟩
    · have eq : x = g c := hx
      rw [eq]
      exact Finset.mem_erase.mpr ⟨fun eq ↦ pc (inj C.1 P.1 eq).symm,C.2⟩

end LatticeRealization

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R2.H1 := LatticeRealization.realize

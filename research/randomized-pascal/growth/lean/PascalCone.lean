import Mathlib

/-! Integer certificates for piecewise linear inequalities on four-dimensional cones. -/
namespace PascalCone
abbrev IVec := Fin 4 → ℤ
abbrev RVec := Fin 4 → ℝ
abbrev Rays := Fin 4 → IVec
abbrev Term := ℤ × IVec

def dot (a b : IVec) : ℤ := a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3

theorem dot_eq_sum (a b : IVec) : dot a b = ∑ j, a j*b j := by
  simp only [dot,Fin.sum_univ_four]
noncomputable def value (a : IVec) (x : RVec) : ℝ := ∑ j, (a j : ℝ) * x j
noncomputable def mix (V : Rays) (t : RVec) : RVec := fun k => ∑ j, t j * (V j k : ℝ)

theorem value_mix (h : IVec) (V : Rays) (t : RVec) :
    value h (mix V t) = ∑ j, t j * (dot h (V j) : ℝ) := by
  simp only [value,mix,dot_eq_sum,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def termsValue (fs : List Term) (x : RVec) : ℝ :=
  (fs.map (fun f => (f.1 : ℝ) * |value f.2 x|)).sum

def denominator : ℤ := 65536

def lowerTerm (w s d : ℤ) : ℤ := if w ≤ 0 then denominator*w*|d| else w*s*d

theorem term_bound (w s : ℤ) (hs : |s| ≤ denominator) (h : IVec)
    (V : Rays) (t : RVec) (ht : ∀ j, 0 ≤ t j) :
    (∑ j, t j * (lowerTerm w s (dot h (V j)) : ℝ)) ≤
      (denominator : ℝ) * w * |value h (mix V t)| := by
  have hD : (0:ℝ) ≤ denominator := by norm_num [denominator]
  have hs' : |(s:ℝ)| ≤ denominator := by exact_mod_cast hs
  rw [value_mix]
  by_cases hw : w ≤ 0
  · simp only [lowerTerm,if_pos hw,Int.cast_mul,Int.cast_abs]
    have htriangle : |∑ j, t j * (dot h (V j):ℝ)| ≤ ∑ j, t j * |(dot h (V j):ℝ)| := by
      simpa only [abs_mul,abs_of_nonneg (ht _)] using
        (Finset.abs_sum_le_sum_abs (fun j => t j * (dot h (V j):ℝ)) Finset.univ)
    have hn : (denominator:ℝ) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD (by exact_mod_cast hw)
    calc
      _ = ((denominator:ℝ)*w)*(∑ j, t j * |(dot h (V j):ℝ)|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ ≤ _ := mul_le_mul_of_nonpos_left htriangle hn
  · simp only [lowerTerm,if_neg hw,Int.cast_mul]
    have hw' : 0 ≤ (w:ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hw))
    let x := ∑ j, t j * (dot h (V j):ℝ)
    have hx : (s:ℝ)*x ≤ (denominator:ℝ)*|x| := calc
      _ ≤ |(s:ℝ)*x| := le_abs_self _
      _ = |(s:ℝ)| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hs' (abs_nonneg _)
    calc
      _ = (w:ℝ) * ((s:ℝ)*x) := by
        simp only [x,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      _ ≤ _ := by simpa only [x,mul_left_comm,mul_assoc,mul_comm] using mul_le_mul_of_nonneg_left hx hw'

def bounds (fs : List Term) (slopes : List ℤ) (v : IVec) : ℤ :=
  match fs with
  | [] => 0
  | (w,h)::rest => lowerTerm w (slopes.headD 0) (dot h v) + bounds rest slopes.tail v

theorem bounds_sound (fs : List Term) (slopes : List ℤ) (hs : ∀ s ∈ slopes, |s| ≤ denominator)
    (V : Rays) (t : RVec) (ht : ∀ j, 0 ≤ t j) :
    (∑ j, t j * (bounds fs slopes (V j) : ℝ)) ≤ (denominator:ℝ)*termsValue fs (mix V t) := by
  induction fs generalizing slopes with
  | nil => simp [bounds, termsValue]
  | cons f fs ih =>
    rcases f with ⟨w,h⟩
    have hh : |slopes.headD 0| ≤ denominator := by
      cases slopes with
      | nil => decide
      | cons s ss => exact hs s (by simp)
    have htail : ∀ s ∈ slopes.tail, |s| ≤ denominator := by
      intro s hmem
      exact hs s (List.mem_of_mem_tail hmem)
    simp only [bounds,Int.cast_add,mul_add,Finset.sum_add_distrib]
    unfold termsValue
    simp only [List.map_cons,List.sum_cons,mul_add]
    have h := add_le_add (term_bound w _ hh h V t ht) (ih _ htail)
    simpa only [termsValue,mul_assoc] using h

theorem leaf_sound (linear : IVec) (fs : List Term) (slopes : List ℤ)
    (hs : ∀ s ∈ slopes, |s| ≤ denominator) (V : Rays)
    (hv : ∀ j, 0 ≤ denominator * dot linear (V j) + bounds fs slopes (V j))
    (t : RVec) (ht : ∀ j, 0 ≤ t j) :
    0 ≤ value linear (mix V t) + termsValue fs (mix V t) := by
  have h := Finset.sum_nonneg (s:=Finset.univ) fun (j : Fin 4) _ =>
    mul_nonneg (ht j) (show (0:ℝ) ≤ (denominator:ℝ)*dot linear (V j) + bounds fs slopes (V j) by exact_mod_cast hv j)
  simp only [mul_add,Finset.sum_add_distrib] at h
  have hl : (∑ j, t j * ((denominator:ℝ)*dot linear (V j))) =
      (denominator:ℝ)*value linear (mix V t) := by
    rw [value_mix,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [hl] at h
  have hb := bounds_sound fs slopes hs V t ht
  norm_num [denominator] at h hb
  linarith


/-- The narrow side of an edge cut, expressed in the new ray generators. -/
theorem replace_ray (V : Rays) (i j : Fin 4) (hij : i ≠ j) (v : IVec)
    (a b g : ℤ) (ha : 0 < a) (hg : 0 < g)
    (hv : ∀ k, g*v k = a*V i k + b*V j k)
    (t : RVec) (ht : ∀ k, 0 ≤ t k) (side : t i * b ≤ t j * a) :
    ∃ u : RVec, (∀ k, 0 ≤ u k) ∧ mix V t = mix (Function.update V i v) u := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  let u : RVec := fun k => if k=i then t i*g/a else if k=j then t j - t i*b/a else t k
  refine ⟨u,?_,?_⟩
  · intro k
    dsimp only [u]
    split_ifs
    · exact div_nonneg (mul_nonneg (ht _) hg'.le) ha'.le
    · exact sub_nonneg.mpr ((div_le_iff₀ ha').mpr side)
    · exact ht _
  · funext k
    have term (l : Fin 4) :
        u l * ((Function.update V i v l k : ℤ):ℝ) =
        t l * (V l k:ℝ) +
          (if l=i then t i*g/a * (v k:ℝ) - t i * (V i k:ℝ) else 0) -
          (if l=j then t i*b/a * (V j k:ℝ) else 0) := by
      by_cases hi : l=i
      · subst l
        simp [u,hij]
      by_cases hj : l=j
      · subst l
        simp [u,hi]
        ring
      · simp [u,hi,hj]
    simp only [mix,term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    have rel : (g:ℝ)*v k = (a:ℝ)*V i k + (b:ℝ)*V j k := by exact_mod_cast hv k
    field_simp [ha'.ne']
    linear_combination -t i * rel

/-- Unpack common slopes from two-bit tags, with explicit values for tag 3. -/
def unpack : ℕ → ℕ → List ℤ → List ℤ
  | 0, _, _ => []
  | n+1, tags, extra =>
      match tags%4 with
      | 0 => 0 :: unpack n (tags/4) extra
      | 1 => denominator :: unpack n (tags/4) extra
      | 2 => (-denominator) :: unpack n (tags/4) extra
      | _ => extra.headD 0 :: unpack n (tags/4) extra.tail

inductive Tree where
  | leaf (slopes : List ℤ)
  | split (i j : Fin 4) (v : IVec) (a b g : ℤ) (left right : Tree)

def valid (linear : IVec) (fs : List Term) (V : Rays) : Tree → Bool
  | .leaf slopes => slopes.all (fun s => decide (|s| ≤ denominator)) &&
      decide (∀ j, 0 ≤ denominator * dot linear (V j) + bounds fs slopes (V j))
  | .split i j v a b g l r =>
      decide (i ≠ j ∧ 0 < a ∧ 0 < b ∧ 0 < g ∧ ∀ k, g*v k = a*V i k + b*V j k) &&
        valid linear fs (Function.update V i v) l && valid linear fs (Function.update V j v) r

theorem valid_sound (linear : IVec) (fs : List Term) (T : Tree) (V : Rays)
    (ok : valid linear fs V T = true) (t : RVec) (ht : ∀ j, 0 ≤ t j) :
    0 ≤ value linear (mix V t) + termsValue fs (mix V t) := by
  induction T generalizing V t with
  | leaf slopes =>
    simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact leaf_sound linear fs slopes ok.1 V ok.2 t ht
  | split i j v a b g l r ihl ihr =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hij,ha,hb,hg,hv⟩,hl⟩,hr⟩ := ok
    rcases le_total (t i * (b:ℝ)) (t j * (a:ℝ)) with h|h
    · obtain ⟨u,hu,he⟩ := replace_ray V i j hij v a b g ha hg hv t ht h
      rw [he]
      exact ihl _ hl u hu
    · obtain ⟨u,hu,he⟩ := replace_ray V j i hij.symm v b a g hb hg
        (fun k => (hv k).trans (add_comm _ _)) t ht h
      rw [he]
      exact ihr _ hr u hu

def axes : Rays := fun i k => if i=k then 1 else 0

theorem orthant (linear : IVec) (fs : List Term) (T : Tree)
    (h : valid linear fs axes T = true) (x : RVec) (hx : ∀ j, 0 ≤ x j) :
    0 ≤ value linear x + termsValue fs x := by
  have he : mix axes x = x := by
    funext k
    simp [mix,axes,mul_ite]
  simpa only [he] using valid_sound linear fs T axes h x hx


def Good (linear : IVec) (fs : List Term) (V : Rays) : Prop :=
  ∀ (x : RVec), (∀ j, 0 ≤ x j) → 0 ≤ value linear (mix V x) + termsValue fs (mix V x)

def Matches (V L R : Rays) (i j : Fin 4) (v : IVec) (a b g : ℤ) : Prop :=
  i ≠ j ∧ 0<a ∧ 0<b ∧ 0<g ∧ (∀ k, g*v k = a*V i k + b*V j k) ∧
    (∀ k h, L k h = Function.update V i v k h) ∧ (∀ k h, R k h = Function.update V j v k h)

instance (V L R : Rays) (i j : Fin 4) (v : IVec) (a b g : ℤ) :
    Decidable (Matches V L R i j v a b g) := by unfold Matches; infer_instance

theorem join (linear : IVec) (fs : List Term) (V L R : Rays) (i j : Fin 4) (v : IVec) (a b g : ℤ)
    (geom : Matches V L R i j v a b g) (hl : Good linear fs L) (hr : Good linear fs R) :
    Good linear fs V := by
  obtain ⟨hij,ha,hb,hg,hv,hL,hR⟩ := geom
  have el : L = Function.update V i v := funext fun k => funext (hL k)
  have er : R = Function.update V j v := funext fun k => funext (hR k)
  subst L; subst R
  intro t ht
  rcases le_total (t i * (b:ℝ)) (t j * (a:ℝ)) with h|h
  · obtain ⟨u,hu,he⟩ := replace_ray V i j hij v a b g ha hg hv t ht h
    rw [he]
    exact hl u hu
  · obtain ⟨u,hu,he⟩ := replace_ray V j i hij.symm v b a g hb hg (fun k => (hv k).trans (add_comm _ _)) t ht h
    rw [he]
    exact hr u hu

#print axioms orthant

end PascalCone

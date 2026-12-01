import OMAStatements.S_mo_439026

/-!
Removing a deepest interior vertex of a path in the free group's Cayley tree
keeps the new edge within the word ball. The local triangle inequality therefore
shows that no factorization through the ball can improve the prescribed cost of
an element of the ball. Infimizing over all such factorizations extends the norm.
-/
namespace FreeBall
open FreeGroup OMA.S_mo_439026

private def wordDist {β : Type*} [DecidableEq β] : List β → List β → ℕ
  | [], t => t.length
  | _::s, [] => s.length+1
  | h::s, k::t => if h=k then wordDist s t else (s.length+1)+(t.length+1)

private lemma wordDist_le {β : Type*} [DecidableEq β] (s t : List β) :
    wordDist s t ≤ s.length+t.length := by
  induction s generalizing t with
  | nil => simp [wordDist]
  | cons a s ih =>
    cases t with
    | nil => simp [wordDist]
    | cons b t =>
      simp only [wordDist, List.length_cons]
      have := ih t
      split <;> omega

private lemma peak {β : Type*} [DecidableEq β] (s t u : List β) (n : ℕ)
    (hs : s.length ≤ t.length) (hu : u.length ≤ t.length)
    (h₁ : wordDist s t ≤ n) (h₂ : wordDist t u ≤ n) : wordDist s u ≤ n := by
  induction t generalizing s u with
  | nil =>
    have es : s = [] := List.length_eq_zero_iff.mp (by simpa using hs)
    have eu : u = [] := List.length_eq_zero_iff.mp (by simpa using hu)
    simp [es,eu,wordDist]
  | cons b t ih =>
    cases s with
    | nil =>
      simp only [wordDist] at h₁ ⊢
      omega
    | cons a s =>
      cases u with
      | nil =>
        simp only [wordDist] at h₂ ⊢
        simpa using hs.trans h₂
      | cons c u =>
        simp only [List.length_cons] at hs hu
        by_cases h : a=b
        · subst a
          by_cases k : b=c
          · subst c; simp [wordDist] at h₁ h₂ ⊢; exact ih s u (by omega) (by omega) h₁ h₂
          · simpa [wordDist,k] using (show s.length+1+(u.length+1) ≤ n by
              simp [wordDist,k] at h₂; omega)
        · have H : s.length+1+(t.length+1) ≤ n := by simpa [wordDist,h] using h₁
          exact (wordDist_le _ _).trans (by simp only [List.length_cons]; omega)

private lemma norm_wordDist {α : Type*} [DecidableEq α] (s t : List (α × Bool))
    (hs : IsReduced s) (ht : IsReduced t) :
    FreeGroup.norm ((FreeGroup.mk s)⁻¹ * FreeGroup.mk t) = wordDist s t := by
  induction s generalizing t with
  | nil => simp [wordDist, FreeGroup.norm, ht.reduce_eq]
  | cons a s ih =>
    cases t with
    | nil =>
      change FreeGroup.norm ((mk (a::s))⁻¹ * 1) = s.length+1
      rw [mul_one, FreeGroup.norm_inv_eq]
      simp only [FreeGroup.norm, toWord_mk, hs.reduce_eq, List.length_cons]
    | cons b t =>
      by_cases e : a=b
      · subst b
        have pref (l : List (α × Bool)) : mk (a::l) = mk [a]*mk l := rfl
        rw [pref s,pref t]
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, wordDist, if_true]
        simpa using ih t hs.tail ht.tail
      · have red : IsReduced (invRev (a::s) ++ (b::t)) := by
          apply List.IsChain.append _ ht
          · intro i hi j hj
            simp [invRev] at hi
            simp at hj
            subst i; subst j
            rcases a with ⟨a,aa⟩; rcases b with ⟨b,bb⟩
            simp only at *
            intro h; subst b; cases aa <;> cases bb <;> simp_all
          · apply IsReduced.of_reduce_eq
            rw [reduce_invRev, hs.reduce_eq]
        rw [inv_mk,mul_mk,FreeGroup.norm,toWord_mk,red.reduce_eq]
        simp [wordDist,e,invRev]; omega

private lemma short_chord {α : Type*} [DecidableEq α] (x y z : FreeGroup α) (n : ℕ)
    (hx : FreeGroup.norm x ≤ FreeGroup.norm y) (hz : FreeGroup.norm z ≤ FreeGroup.norm y)
    (h₁ : FreeGroup.norm (x⁻¹*y) ≤ n) (h₂ : FreeGroup.norm (y⁻¹*z) ≤ n) :
    FreeGroup.norm (x⁻¹*z) ≤ n := by
  have d (a b : FreeGroup α) : FreeGroup.norm (a⁻¹*b) = wordDist a.toWord b.toWord := by
    simpa only [mk_toWord] using norm_wordDist a.toWord b.toWord isReduced_toWord isReduced_toWord
  rw [d] at h₁ h₂ ⊢
  exact peak _ _ _ n hx hz h₁ h₂

private def lengthCost {G : Type} [Group G] (f : G → ℝ) (x : G) : List G → G → ℝ
  | [], y => f (x⁻¹*y)
  | z::zs, y => f (x⁻¹*z) + lengthCost f z zs y

private def shortPath {α : Type} [DecidableEq α] (n : ℕ) (x : FreeGroup α) :
    List (FreeGroup α) → FreeGroup α → Prop
  | [], y => FreeGroup.norm (x⁻¹*y) ≤ n
  | z::zs, y => FreeGroup.norm (x⁻¹*z) ≤ n ∧ shortPath n z zs y

private lemma edge_triangle {α : Type} [DecidableEq α] {n : ℕ} {f : FreeGroup α → ℝ}
    (hf : IsPartialNorm {g | FreeGroup.norm g ≤ n} f) (x v z : FreeGroup α)
    (h₁ : FreeGroup.norm (x⁻¹*v) ≤ n) (h₂ : FreeGroup.norm (v⁻¹*z) ≤ n)
    (h₃ : FreeGroup.norm (x⁻¹*z) ≤ n) :
    f (x⁻¹*z) ≤ f (x⁻¹*v) + f (v⁻¹*z) := by
  simpa [mul_assoc] using hf.2.2.2 _ h₁ _ h₂ (by simpa [mul_assoc] using h₃)

private lemma compress_path {α : Type} [DecidableEq α] {n D : ℕ} {f : FreeGroup α → ℝ}
    (hf : IsPartialNorm {g | FreeGroup.norm g ≤ n} f) (x : FreeGroup α)
    (m : List (FreeGroup α)) (y : FreeGroup α)
    (hx : FreeGroup.norm x ≤ D) (hy : FreeGroup.norm y ≤ D)
    (bound : ∀ z ∈ m, FreeGroup.norm z ≤ D)
    (hit : ∃ z ∈ m, FreeGroup.norm z = D) (ok : shortPath n x m y) :
    ∃ m', m'.length < m.length ∧ shortPath n x m' y ∧
      lengthCost f x m' y ≤ lengthCost f x m y := by
  induction m generalizing x with
  | nil => simp at hit
  | cons v rest ih =>
    have hv := bound v (by simp)
    obtain ⟨h₁, more⟩ := ok
    by_cases top : FreeGroup.norm v = D
    · cases rest with
      | nil =>
        have chord := short_chord x v y n (top ▸ hx) (top ▸ hy) h₁ more
        exact ⟨[],by simp,chord,edge_triangle hf x v y h₁ more chord⟩
      | cons z zs =>
        obtain ⟨h₂,tailOK⟩ := more
        have hz := bound z (by simp)
        have chord := short_chord x v z n (top ▸ hx) (top ▸ hz) h₁ h₂
        refine ⟨z::zs,by simp,⟨chord,tailOK⟩,?_⟩
        simp only [lengthCost]
        linarith [edge_triangle hf x v z h₁ h₂ chord]
    · have hit' : ∃ z ∈ rest, FreeGroup.norm z = D := by
        obtain ⟨z,hz,hd⟩ := hit
        rcases List.mem_cons.mp hz with rfl|h
        · exact (top hd).elim
        · exact ⟨z,h,hd⟩
      obtain ⟨r,hr,hok,hcost⟩ := ih v hv (fun z hz => bound z (by simp [hz])) hit' more
      exact ⟨v::r,by simpa using hr,⟨h₁,hok⟩,add_le_add_right hcost _⟩

private lemma path_bound {α : Type} [DecidableEq α] {n : ℕ} {f : FreeGroup α → ℝ}
    (hf : IsPartialNorm {g | FreeGroup.norm g ≤ n} f)
    (k : ℕ) : ∀ (x : FreeGroup α) (m : List (FreeGroup α)) (y : FreeGroup α),
    m.length = k → FreeGroup.norm x ≤ n → FreeGroup.norm y ≤ n → shortPath n x m y →
    f y ≤ f x + lengthCost f x m y := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x m y len hx hy ok
    have step (a b : FreeGroup α) (aa : FreeGroup.norm a ≤ n) (bb : FreeGroup.norm b ≤ n)
        (ab : FreeGroup.norm (a⁻¹*b) ≤ n) : f b ≤ f a + f (a⁻¹*b) := by
      simpa using hf.2.2.2 a aa _ ab (by simpa using bb)
    by_cases inside : ∀ z ∈ m, FreeGroup.norm z ≤ n
    · cases m with
      | nil => exact step x y hx hy ok
      | cons v vs =>
        have hv := inside v (by simp)
        have first := step x v hx hv ok.1
        have tail := ih vs.length (by simp at len; omega) v vs y rfl hv hy ok.2
        dsimp only [lengthCost]; linarith
    · push Not at inside
      obtain ⟨z,hz,hzn⟩ := inside
      classical
      obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image m.toFinset FreeGroup.norm ⟨z,by simpa using hz⟩
      have hn : n ≤ FreeGroup.norm v := (hzn.le.trans (hmax z (by simpa using hz)))
      obtain ⟨m',lt,ok',bound⟩ := compress_path hf x m y (hx.trans hn) (hy.trans hn)
        (fun g hg => hmax g (by simpa using hg)) ⟨v,by simpa using hv,rfl⟩ ok
      exact (ih _ (lt.trans_le len.le) _ _ _ rfl hx hy ok').trans (add_le_add_right bound _)

private def vertices {G : Type} [Group G] (x : G) : List G → List G
  | [] => []
  | z::zs => x*z :: vertices (x*z) zs

private lemma path_of_factors {α : Type} [DecidableEq α] {n : ℕ} {f : FreeGroup α → ℝ}
    (hf : IsPartialNorm {g | FreeGroup.norm g ≤ n} f) (l : List (FreeGroup α))
    (ok : ∀ g ∈ l, FreeGroup.norm g ≤ n) (x : FreeGroup α) :
    shortPath n x (vertices x l) (x*l.prod) ∧
    lengthCost f x (vertices x l) (x*l.prod) = (l.map f).sum := by
  induction l generalizing x with
  | nil => simp [vertices,shortPath,lengthCost,hf.2.1]
  | cons z zs ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun g hg => ok g (by simp [hg])) (x*z)
    simpa [vertices,shortPath,lengthCost,← mul_assoc] using
      (show (FreeGroup.norm z ≤ n ∧ shortPath n (x*z) (vertices (x*z) zs) ((x*z)*zs.prod)) ∧
        f z + lengthCost f (x*z) (vertices (x*z) zs) ((x*z)*zs.prod) = f z+(zs.map f).sum from
        ⟨⟨ok z (by simp),h₁⟩,by rw [h₂]⟩)

private def costs {α : Type} [DecidableEq α] (n : ℕ) (f : FreeGroup α → ℝ) (x : FreeGroup α) :
    Set ℝ := {a | ∃ l : List (FreeGroup α), (∀ z ∈ l, FreeGroup.norm z ≤ n) ∧
      l.prod = x ∧ (l.map f).sum = a}

private lemma words_generate {α : Type} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (f : FreeGroup α → ℝ) (x : FreeGroup α) : (costs n f x).Nonempty := by
  let letter (b : α × Bool) := FreeGroup.mk [b]
  have product (l : List (α × Bool)) : (l.map letter).prod = FreeGroup.mk l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons,List.prod_cons,ih]; rfl
  refine ⟨_,x.toWord.map letter,?_,(product _).trans mk_toWord,rfl⟩
  intro z hz
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
  exact (FreeGroup.norm_mk_le (L₁ := [b])).trans hn

private lemma costs_lb {α : Type} [DecidableEq α] {n : ℕ} {f : FreeGroup α → ℝ}
    (hf : IsPartialNorm {g | FreeGroup.norm g ≤ n} f) (x : FreeGroup α) :
    0 ∈ lowerBounds (costs n f x) := by
  rintro _ ⟨l,hl,_,rfl⟩
  apply List.sum_nonneg
  intro a ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  exact hf.1 w (hl w hw)

private lemma inverse_cost {α : Type} [DecidableEq α] {n : ℕ} {f : FreeGroup α → ℝ}
    (hf : IsPartialNorm {g | FreeGroup.norm g ≤ n} f) (x : FreeGroup α) :
    costs n f x ⊆ costs n f x⁻¹ := by
  rintro c ⟨l,hl,rfl,rfl⟩
  refine ⟨(l.map fun z => z⁻¹).reverse, ?_,(List.prod_inv_reverse l).symm,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    simpa using hl w hw
  · rw [List.map_reverse, List.sum_reverse,List.map_map]
    congr 1
    apply List.map_congr_left
    exact fun w hw => hf.2.2.1 w (hl w hw)

private lemma append_cost {α : Type} [DecidableEq α] {n : ℕ} {f : FreeGroup α → ℝ}
    {x y : FreeGroup α} {a b : ℝ} (ha : a ∈ costs n f x) (hb : b ∈ costs n f y) :
    a+b ∈ costs n f (x*y) := by
  obtain ⟨l,hl,rfl,rfl⟩ := ha
  obtain ⟨m,hm,rfl,rfl⟩ := hb
  refine ⟨l++m,fun z hz => (List.mem_append.mp hz).elim (hl z) (hm z),?_,?_⟩ <;> simp

theorem solve : type_of% @OMA.S_mo_439026.main := by
  intro α _ n
  refine ⟨by simp, fun g h => by simpa using h, ?_⟩
  intro f hf
  by_cases zero : n=0
  · refine ⟨fun _ => 0,by simp [IsGroupNorm],?_⟩
    intro x hx
    have h : FreeGroup.norm x ≤ 0 := zero ▸ hx
    rw [FreeGroup.norm_eq_zero.mp (Nat.eq_zero_of_le_zero h), hf.2.1]
  have ne := words_generate (Nat.pos_of_ne_zero zero) f
  let N (x : FreeGroup α) := sInf (costs n f x)
  have upper (x : FreeGroup α) (c : ℝ) (hc : c ∈ costs n f x) : N x ≤ c :=
    csInf_le ⟨0,costs_lb hf x⟩ hc
  have agrees (x : FreeGroup α) (hx : FreeGroup.norm x ≤ n) : N x = f x := by
    apply le_antisymm (upper x _ ⟨[x],by simpa using hx,by simp,by simp⟩)
    apply le_csInf (ne x)
    rintro _ ⟨l,hl,hp,rfl⟩
    obtain ⟨ok, cost⟩ := path_of_factors hf l hl 1
    simp only [one_mul,hp] at ok cost
    have bound := path_bound hf _ 1 _ x rfl (by simp) hx ok
    rwa [hf.2.1,zero_add,cost] at bound
  refine ⟨N,⟨fun x => le_csInf (ne x) (costs_lb hf x),?_,?_,?_⟩,agrees⟩
  · exact (agrees 1 (by simp)).trans hf.2.1
  · intro x
    apply congrArg sInf
    exact Set.Subset.antisymm (by simpa using inverse_cost hf x⁻¹) (inverse_cost hf x)
  · intro x y
    have bound (a : ℝ) (ha : a ∈ costs n f x) : N (x*y)-a ≤ N y := by
      apply le_csInf (ne y)
      intro b hb
      linarith [upper (x*y) _ (append_cost ha hb)]
    have lower : N (x*y)-N y ≤ N x := by
      apply le_csInf (ne x)
      intro a ha
      linarith [bound a ha]
    linarith

end FreeBall

theorem OMA.solution : type_of% @OMA.S_mo_439026.main := FreeBall.solve

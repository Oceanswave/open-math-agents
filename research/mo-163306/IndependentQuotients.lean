import Mathlib

namespace VerretQuotient

abbrev Four := Multiplicative (ZMod 4)
abbrev Two := Multiplicative (ZMod 2)
abbrev Klein := Two × Two

private def character : Fin 3 → Klein →* Two :=
  ![MonoidHom.fst Two Two, MonoidHom.snd Two Two, MonoidHom.fst Two Two * MonoidHom.snd Two Two]

private def tors {P : Type*} [Group P] (n : ℕ) (S : Subgroup P) : Set P :=
  {x | x ∈ S ∧ x ^ n = 1}

private theorem tors_transfer {P : Type*} [Group P] [Finite P] (n : ℕ)
    {S T : Subgroup P} (e : S ≃* T) (h : ∀ x : P, x ^ n = 1 → x ∈ S) :
    ∀ x : P, x ^ n = 1 → x ∈ T := by
  let move {A B : Subgroup P} (v : A ≃* B) (x : tors n A) : tors n B := by
    let a : A := ⟨x.val, x.property.1⟩
    have ha : a ^ n = 1 := Subtype.ext x.property.2
    exact ⟨v a, (v a).property, congrArg Subtype.val (by simpa using congrArg v ha : v a ^ n = 1)⟩
  have he : tors n S ≃ tors n T :=
    { toFun := move e
      invFun := move e.symm
      left_inv := fun x => Subtype.ext (congrArg (fun a : S => (a : P)) (e.symm_apply_apply ⟨x.val,x.property.1⟩))
      right_inv := fun x => Subtype.ext (congrArg (fun a : T => (a : P)) (e.apply_symm_apply ⟨x.val,x.property.1⟩)) }
  have inc : tors n T ⊆ tors n S := fun _ hx => ⟨h _ hx.2, hx.2⟩
  have eq := Set.eq_of_subset_of_ncard_le inc (Set.ncard_congr' he).le
  intro x hx
  exact (show x ∈ tors n T from eq ▸ (show x ∈ tors n S from ⟨h x hx,hx⟩)).1

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
private theorem enum : ∀ a b c w : Klein, character 0 a ≠ 1 → character 1 b ≠ 1 →
        character 2 c ≠ 1 → w = 1 ∨ w = a ∨ w = b ∨ w = c ∨
        w = a*b ∨ w = a*c ∨ w = b*c := by
  intro a b c w
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases w <;> decide

-- The least-exponent argument and the three Klein characters build on @thehalvo's
-- notes 732429 and 732451. The transfer and joint surjectivity argument are new.
theorem joint_surjective {P : Type*} [Group P] [Finite P] (M N : Subgroup P)
    [M.Normal] [N.Normal] (hp : IsPGroup 2 P) (ek : M ≃* N)
    (ec : P ⧸ M ≃* Four) (ev : P ⧸ N ≃* Klein)
    (eh : ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)) :
    Function.Surjective (fun x : P => (ec (QuotientGroup.mk x), ev (QuotientGroup.mk x))) := by
  classical
  let f := ec.toMonoidHom.comp (QuotientGroup.mk' M)
  let q := ev.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := ec.surjective.comp (QuotientGroup.mk'_surjective M)
  have hq : Function.Surjective q := ev.surjective.comp (QuotientGroup.mk'_surjective N)
  have hfk : f.ker = M := by simp [f]
  have hqk : q.ker = N := by simp [q]
  have hfm (x : P) : x ∈ M ↔ f x = 1 := by rw [← hfk]; rfl
  have hqn (x : P) : x ∈ N ↔ q x = 1 := by rw [← hqk]; rfl
  let H (i : Fin 3) := ((character i).comp q).ker
  have hmem (i : Fin 3) (x : P) : x ∈ H i ↔ character i (q x) = 1 := Iff.rfl
  have hsub (i : Fin 3) : N ≤ H i := fun x hx => (hmem i x).mpr (by rw [(hqn x).mp hx, map_one])
  have hlt (i : Fin 3) : N < H i := by
    apply lt_of_le_of_ne (hsub i)
    obtain ⟨v, hv, hi⟩ := (show ∀ j, ∃ v : Klein, v ≠ 1 ∧ character j v = 1 by decide) i
    obtain ⟨x, hx⟩ := hq v
    intro he
    have hxH : x ∈ H i := (hmem i x).mpr (hx ▸ hi)
    exact hv (hx ▸ (hqn x).mp (he ▸ hxH))
  have htop (i : Fin 3) : H i < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    obtain ⟨v, hv⟩ := (show ∀ j, ∃ v : Klein, character j v ≠ 1 by decide) i
    obtain ⟨x, hx⟩ := hq v
    intro he
    exact hv (hx ▸ (hmem i x).mp (he ▸ Subgroup.mem_top x))
  have hinter (x : P) (hall : ∀ i, x ∈ H i) : x ∈ N :=
    (hqn x).mpr ((show ∀ v : Klein, (∀ i, character i v = 1) → v = 1 by decide) (q x) hall)
  let feasible (k : ℕ) := ∃ t : P, f t ^ 2 ≠ 1 ∧ t ^ (2 ^ k) = 1
  have hex : ∃ k, feasible k := by
    obtain ⟨v, hv⟩ : ∃ v : Four, v ^ 2 ≠ 1 := by decide
    obtain ⟨t, ht⟩ := hf v
    obtain ⟨k, hk⟩ := (isPGroup_iff_pow_pow_eq_one.mp hp) t
    exact ⟨k, t, ht ▸ hv, hk⟩
  have hmin := Nat.find_spec hex
  obtain ⟨t, ht, htp⟩ := hmin
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind] at htp
    have ht1 : t = 1 := by simpa using htp
    simp [ht1] at ht
  | succ k =>
    let n := 2 ^ k
    have hk : k < Nat.find hex := by omega
    have hsmall (x : P) (hx : x ^ n = 1) : f x ^ 2 = 1 := by
      by_contra h
      exact Nat.find_min hex hk ⟨x, h, hx⟩
    let d := t ^ 2
    have hdM : d ∉ M := fun h => ht (by simpa [d] using (hfm d).mp h)
    have hdn : d ^ n = 1 := by
      change (t ^ 2) ^ (2 ^ k) = 1
      rw [← pow_mul]
      rw [hfind, pow_succ'] at htp
      exact htp
    have escapes (i : Fin 3) : ∃ x : P, x ^ n = 1 ∧ x ∉ H i := by
      by_contra! no
      have allN (x : P) (hx : x ^ n = 1) : x ∈ N := by
        apply hinter
        intro j
        exact tors_transfer n (eh _ _ (hlt i) (htop i) (hlt j) (htop j)).some no x hx
      exact hdM (tors_transfer n ek.symm allN d hdn)
    obtain ⟨a, ha, ha'⟩ := escapes 0
    obtain ⟨b, hb, hb'⟩ := escapes 1
    obtain ⟨c, hc, hc'⟩ := escapes 2
    have evenLift (w : Klein) : ∃ x : P, q x = w ∧ f x ^ 2 = 1 := by
      have mulEven (x y : P) (hx : f x ^ 2 = 1) (hy : f y ^ 2 = 1) :
          f (x*y) ^ 2 = 1 := by simp [map_mul,mul_pow,hx,hy]
      rcases enum (q a) (q b) (q c) w ha' hb' hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨1, map_one _, by simp⟩
      · exact ⟨a, rfl, hsmall a ha⟩
      · exact ⟨b, rfl, hsmall b hb⟩
      · exact ⟨c, rfl, hsmall c hc⟩
      · exact ⟨a*b, map_mul .., mulEven a b (hsmall a ha) (hsmall b hb)⟩
      · exact ⟨a*c, map_mul .., mulEven a c (hsmall a ha) (hsmall c hc)⟩
      · exact ⟨b*c, map_mul .., mulEven b c (hsmall b hb) (hsmall c hc)⟩
    obtain ⟨u,hu,hu₂⟩ := evenLift (q t)
    let z := t*u⁻¹
    have hz : q z = 1 := by simp [z,hu]
    have hz₂ : f z ^ 2 ≠ 1 := by simpa [z,map_mul,mul_pow,inv_pow,hu₂] using ht
    rintro ⟨s,w⟩
    obtain ⟨v,hv,_⟩ := evenLift w
    obtain ⟨j,hj⟩ := (show ∀ a b : Four, a^2 ≠ 1 → ∃ j : Fin 4, a^j.val=b by decide)
      (f z) (s*(f v)⁻¹) hz₂
    refine ⟨z^j.val*v, Prod.ext ?_ ?_⟩
    · change f (z^j.val*v) = s
      simp only [map_mul,map_pow,hj]; group
    · change q (z^j.val*v) = w
      simp [hz,hv]

/-- No finite 2-group generated by two elements can answer Verret's question positively. -/
theorem not_two_generated {P : Type*} [Group P] [Finite P] (M N : Subgroup P)
    [M.Normal] [N.Normal] (hp : IsPGroup 2 P) (ek : M ≃* N)
    (ec : P ⧸ M ≃* Four) (ev : P ⧸ N ≃* Klein)
    (eh : ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H))
    (a b : P) : Subgroup.closure ({a,b} : Set P) ≠ ⊤ := by
  let f := ec.toMonoidHom.comp (QuotientGroup.mk' M)
  let q := ev.toMonoidHom.comp (QuotientGroup.mk' N)
  let h := f.prod q
  have sur : Function.Surjective h := joint_surjective M N hp ek ec ev eh
  let Powers (u v : Four × Klein) : Subgroup (Four × Klein) :=
    { carrier := {x | ∃ i j : ℕ, x = u^i*v^j}
      one_mem' := ⟨0,0,by simp⟩
      mul_mem' := by rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩; exact ⟨i+k,j+l,by simp only [pow_add]; ac_rfl⟩
      inv_mem' := by
        rintro _ ⟨i,j,rfl⟩
        have four (y : Four × Klein) : y^4=1 := (show ∀ z : Four × Klein, z^4=1 by decide) y
        exact ⟨3*i,3*j,by
          rw [eq_comm,eq_inv_iff_mul_eq_one]
          calc u ^ (3*i) * v ^ (3*j) * (u^i*v^j) =
              (u^(3*i)*u^i)*(v^(3*j)*v^j) := by ac_rfl
            _ = 1 := by rw [← pow_add, ← pow_add, show 3*i+i=4*i by omega,
                              show 3*j+j=4*j by omega,pow_mul,pow_mul,four,four]; simp⟩ }
  have exOdd : ∀ u v : Four × Klein, ∃ w : Four × Klein,
      ∀ i j : Fin 4, w ≠ u^i.val*v^j.val := by
    intro u v
    -- Passing to the quotient of exponent two leaves a three-dimensional vector space.
    have component : ∀ p r : Two × Klein, ∃ w : Two × Klein,
        w ≠ 1 ∧ w ≠ p ∧ w ≠ r ∧ w ≠ p*r := by
      intro p r
      fin_cases p <;> fin_cases r <;> decide
    let parity : Four →* Two := AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
    let pi : Four × Klein →* Two × Klein := MonoidHom.prodMap parity (MonoidHom.id _)
    obtain ⟨w,h1,h2,h3,h4⟩ := component (pi u) (pi v)
    obtain ⟨x,hx⟩ := (show ∀ z : Two, ∃ t : Four, parity t=z by decide) w.1
    let w' : Four × Klein := (x,w.2)
    have hw : pi w' = w := Prod.ext hx rfl
    refine ⟨w',?_⟩
    intro i j hij
    have hpow : ∀ (y : Two × Klein) (k : Fin 4), y^k.val=1 ∨ y^k.val=y := by decide
    have himage := congrArg pi hij
    rw [hw,map_mul,map_pow,map_pow] at himage
    rcases hpow (pi u) i with hi|hi <;> rcases hpow (pi v) j with hj|hj <;>
      simp_all
  intro gen
  have small : Subgroup.closure ({a,b} : Set P) ≤ (Powers (h a) (h b)).comap h := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl|hx)
    · exact ⟨1,0,by simp⟩
    · have hx' : x=b := hx
      subst x; exact ⟨0,1,by simp⟩
  obtain ⟨w,hw⟩ := exOdd (h a) (h b)
  obtain ⟨y,hy⟩ := sur w
  obtain ⟨i,j,hij⟩ := small (x := y) (gen ▸ Subgroup.mem_top y)
  have red (u : Four × Klein) (n : ℕ) : u^(n%4)=u^n :=
    by
      conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, (show ∀ z : Four × Klein, z^4=1 by decide) u, one_pow, mul_one]
  apply hw ⟨i%4,by omega⟩ ⟨j%4,by omega⟩
  simpa only [red,← hy] using hij

end VerretQuotient
#print axioms VerretQuotient.joint_surjective

#print axioms VerretQuotient.not_two_generated

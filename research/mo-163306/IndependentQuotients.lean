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


/-- The elements killed by a suitable power of two in the even cyclic preimage are not closed under multiplication. -/
theorem nonclosed_torsion_necessary {P : Type*} [Group P] [Finite P] (M N : Subgroup P)
    [M.Normal] [N.Normal] (hp : IsPGroup 2 P) (ek : M ≃* N)
    (ec : P ⧸ M ≃* Four) (ev : P ⧸ N ≃* Klein)
    (eh : ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)) :
    ∃ (k : ℕ) (a b : P), a^(2^k)=1 ∧ b^(2^k)=1 ∧ (ec (QuotientGroup.mk a))^2=1 ∧ (ec (QuotientGroup.mk b))^2=1 ∧ (a*b)^(2^k)≠1 := by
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
    by_contra! none
    let S : Subgroup P :=
      { carrier := {x | x^n=1}
        one_mem' := one_pow n
        mul_mem' := fun {x y} hx hy => none k x y hx hy (hsmall x hx) (hsmall y hy)
        inv_mem' := fun {x} hx => by change x⁻¹^n=1; rw [inv_pow,show x^n=1 from hx,inv_one] }
    let F := f.comp S.subtype
    let Q := q.comp S.subtype
    have onto : Function.Surjective Q := by
      intro w
      rcases enum (q a) (q b) (q c) w ha' hb' hc' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨1,map_one _⟩
      · exact ⟨⟨a,ha⟩,rfl⟩
      · exact ⟨⟨b,hb⟩,rfl⟩
      · exact ⟨⟨c,hc⟩,rfl⟩
      · exact ⟨⟨a*b,S.mul_mem ha hb⟩,map_mul q a b⟩
      · exact ⟨⟨a*c,S.mul_mem ha hc⟩,map_mul q a c⟩
      · exact ⟨⟨b*c,S.mul_mem hb hc⟩,map_mul q b c⟩
    have qfour : Nat.card Q.range=4 := by
      rw [MonoidHom.range_eq_top.mpr onto,Nat.card_congr (Subgroup.topEquiv (G:=Klein)).toEquiv,
          Nat.card_eq_fintype_card]; decide
    let even := {v : Four // v^2=1}
    have ftwo : Nat.card F.range ≤ 2 := by
      let incl (z : F.range) : even := ⟨z.val,by
        obtain ⟨x,hx⟩ := z.property
        rw [←hx]; exact hsmall x x.property⟩
      have hc := Nat.card_le_card_of_injective incl (fun x y h => Subtype.ext (congrArg (fun t : even => t.val) h))
      have count : Nat.card even=2 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    let eqKer {A : Type} [Group A] (u : P →* A) (T : Subgroup P) (hu : u.ker=T) :
        (u.comp S.subtype).ker ≃ {x : T // x.val^n=1} :=
      { toFun := fun x => ⟨⟨x.val.val,hu ▸ (show x.val.val∈u.ker from x.property)⟩,x.val.property⟩
        invFun := fun x => ⟨⟨x.val.val,x.property⟩,hu.symm ▸ x.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let move : {x : M // x.val^n=1} ≃ {x : N // x.val^n=1} :=
      { toFun := fun x => ⟨ek x.val,by
          have hx : x.val^n=1 := Subtype.ext x.property
          exact congrArg Subtype.val (by simpa using congrArg ek hx : (ek x.val)^n=1)⟩
        invFun := fun x => ⟨ek.symm x.val,by
          have hx : x.val^n=1 := Subtype.ext x.property
          exact congrArg Subtype.val (by simpa using congrArg ek.symm hx : (ek.symm x.val)^n=1)⟩
        left_inv := fun x => Subtype.ext (ek.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (ek.apply_symm_apply x.val) }
    have same : Nat.card F.ker=Nat.card Q.ker :=
      Nat.card_congr (((eqKer f M hfk).trans move).trans (eqKer q N hqk).symm)
    have mf := F.ker.card_mul_index
    have mq := Q.ker.card_mul_index
    rw [Subgroup.index_ker,qfour] at mq
    rw [Subgroup.index_ker,same] at mf
    have pos : 0 < Nat.card Q.ker := Nat.card_pos
    have eq := Nat.eq_of_mul_eq_mul_left pos (mf.trans mq.symm)
    omega

theorem noncommuting_even_lifts {P : Type*} [Group P] [Finite P] (M N : Subgroup P)
    [M.Normal] [N.Normal] (hp : IsPGroup 2 P) (ek : M ≃* N)
    (ec : P ⧸ M ≃* Four) (ev : P ⧸ N ≃* Klein)
    (eh : ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)) :
    ∃ a b : P, (ec (QuotientGroup.mk a))^2=1 ∧ (ec (QuotientGroup.mk b))^2=1 ∧ ¬Commute a b := by
  obtain ⟨k,a,b,ha,hb,ea,eb,fail⟩ := nonclosed_torsion_necessary M N hp ek ec ev eh
  exact ⟨a,b,ea,eb,fun h => fail (by rw [h.mul_pow,ha,hb,mul_one])⟩

private theorem square_commutes {P : Type*} [Group P] (c m : P)
    (centralCom : c*m*c⁻¹*m⁻¹ ∈ Subgroup.center P) (centralSq : m^2 ∈ Subgroup.center P) :
    Commute (c^2) m := by
  let z := c*m*c⁻¹*m⁻¹
  have comm (a : P) : Commute a z := (Subgroup.mem_center_iff.mp centralCom) a
  have conj : c*m*c⁻¹=z*m := by dsimp [z]; group
  have ce : c*(m^2)*c⁻¹=m^2 := by
    rw [Subgroup.mem_center_iff.mp centralSq c]; group
  have zeq : z^2=1 := by
    have e : z^2*m^2=m^2 := calc
      _ = (z*m)^2 := ((comm m).symm.mul_pow 2).symm
      _ = (c*m*c⁻¹)^2 := by rw [conj]
      _ = c*(m^2)*c⁻¹ := by simp only [pow_two]; group
      _ = m^2 := ce
    exact mul_right_cancel (b:=m^2) (by simpa using e : z^2*m^2=1*m^2)
  have conj2 : c^2*m*(c^2)⁻¹=m := calc
    _ = c*(c*m*c⁻¹)*c⁻¹ := by simp only [pow_two]; group
    _ = c*(z*m)*c⁻¹ := by rw [conj]
    _ = z*(c*m*c⁻¹) := by rw [←mul_assoc,(comm c).eq]; group
    _ = m := by rw [conj,←mul_assoc,←sq,zeq,one_mul]
  show c^2*m=m*c^2
  calc _ = (c^2*m*(c^2)⁻¹)*c^2 := by group
       _ = _ := by rw [conj2]

/-- The common kernel of the two quotient maps cannot be central.
In particular no central extension of C4 × C2 × C2 can furnish a witness using its central kernel. -/
theorem noncentral_intersection {P : Type*} [Group P] [Finite P] (M N : Subgroup P)
    [M.Normal] [N.Normal] (hp : IsPGroup 2 P) (ek : M ≃* N)
    (ec : P ⧸ M ≃* Four) (ev : P ⧸ N ≃* Klein)
    (eh : ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)) :
    ¬M ⊓ N ≤ Subgroup.center P := by
  classical
  intro central
  let f := ec.toMonoidHom.comp (QuotientGroup.mk' M)
  let q := ev.toMonoidHom.comp (QuotientGroup.mk' N)
  have hfm (x : P) : x∈M ↔ f x=1 := by change x∈M ↔ ec (QuotientGroup.mk x)=1; simp
  have hqn (x : P) : x∈N ↔ q x=1 := by change x∈N ↔ ev (QuotientGroup.mk x)=1; simp
  have center (x : P) (a : f x=1) (b : q x=1) : x∈Subgroup.center P :=
    central ⟨(hfm x).mpr a,(hqn x).mpr b⟩
  let g : Four := Multiplicative.ofAdd (1 : ZMod 4)
  obtain ⟨c,hc⟩ := joint_surjective M N hp ek ec ev eh (g,1)
  have fc : f c=g := congrArg Prod.fst hc
  have qc : q c=1 := congrArg Prod.snd hc
  have decompN (x : N) : ∃ (i : ℕ) (z : P), z∈Subgroup.center P ∧ (x:P)=c^i*z := by
    have cycle : ∀ a : Four, ∃ i : Fin 4, g^i.val=a := by decide
    obtain ⟨i,hi⟩ := cycle (f x)
    refine ⟨i.val,(c^i.val)⁻¹*x,center _ ?_ ?_,by group⟩
    · rw [map_mul,map_inv,map_pow,fc,hi,inv_mul_cancel]
    · rw [map_mul,map_inv,map_pow,qc,(hqn x).mp x.property]; simp
  have ncomm (x y : N) : Commute x y := by
    obtain ⟨i,z,hz,xe⟩ := decompN x
    obtain ⟨j,w,hw,ye⟩ := decompN y
    change x*y=y*x
    apply Subtype.ext
    change (x:P)*y=(y:P)*x
    rw [xe,ye]
    have cz (a : P) : Commute a z := Subgroup.mem_center_iff.mp hz a
    have cw (a : P) : Commute a w := Subgroup.mem_center_iff.mp hw a
    exact (((Commute.refl c).pow_pow i j).mul_right (cw _)).mul_left (cz _).symm
  have mcomm (x y : P) (hx : x∈M) (hy : y∈M) : Commute x y := by
    let a : M := ⟨x,hx⟩
    let b : M := ⟨y,hy⟩
    have h : a*b=b*a := ek.injective (by simpa using (ncomm (ek a) (ek b)).eq)
    exact congrArg Subtype.val h
  have mcentral (m : P) (hm : m∈M) : Commute (c^2) m := by
    apply square_commutes
    · apply center
      · simp [(hfm m).mp hm]
      · simp [qc]
    · apply center
      · simp [(hfm m).mp hm]
      · rw [map_pow]; exact (show ∀ v : Klein, v^2=1 by decide) _
  have decompE (x : P) (hx : f x^2=1) : ∃ (i : ℕ) (m : P), m∈M ∧ x=(c^2)^i*m := by
    obtain ⟨i,hi⟩ := (show ∀ a : Four, a^2=1 → ∃ i : Fin 2, (g^2)^i.val=a by decide) (f x) hx
    refine ⟨i,((c^2)^i.val)⁻¹*x,(hfm _).mpr ?_,by group⟩
    simp [fc,hi]
  obtain ⟨a,b,ha,hb,no⟩ := noncommuting_even_lifts M N hp ek ec ev eh
  obtain ⟨i,x,hx,rfl⟩ := decompE a ha
  obtain ⟨j,y,hy,rfl⟩ := decompE b hb
  apply no
  exact (((Commute.refl (c^2)).pow_pow i j).mul_right ((mcentral y hy).pow_left i)).mul_left
    (((mcentral x hx).symm.pow_right j).mul_right (mcomm x y hx hy))

end VerretQuotient
#print axioms VerretQuotient.noncentral_intersection

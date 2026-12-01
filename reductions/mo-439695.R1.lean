import OMAStatements.S_mo_439695

/-!
A solvable group with p, q and r dividing its order just once and elements
of all three pairwise orders has an element of order pqr. This conclusion
even dispenses with oddness and reality of the original witnesses.

For arbitrary groups, quotient by nontrivial abelian normal subgroups.
A kernel prime to pqr preserves all three pair orders and witnesses lift
back. Otherwise the kernel contains a characteristic Sylow subgroup of
one of the three prime orders. Its normal centralizer contains all the
elements of the complementary pair order, giving the required triple.
-/
namespace OMA.R_mo_439695_R1

open Subgroup OMA.S_mo_439695

private lemma quotient_coprime {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    {p : ℕ} (hp : p.Prime) (honce : ¬ p^2 ∣ Nat.card G) (hN : p ∣ Nat.card N) :
    p.Coprime (Nat.card (G ⧸ N)) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hq
  apply honce
  rw [pow_two, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  exact Nat.mul_dvd_mul hq hN

private lemma mem_of_quotient_coprime {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (x : G) (hc : (orderOf x).Coprime (Nat.card (G ⧸ N))) : x ∈ N := by
  apply (QuotientGroup.eq_one_iff x).mp
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes hc (orderOf_map_dvd (QuotientGroup.mk' N) x) (orderOf_dvd_natCard _)

private lemma has_order_power {G : Type*} [Group G] {x : G} {a b : ℕ} (ha : 0 < a)
    (h : orderOf x = a*b) : orderOf (x^a) = b := by
  rw [orderOf_pow_of_dvd ha.ne' (by rw [h]; exact dvd_mul_right _ _), h, Nat.mul_div_cancel_left _ ha]

private lemma factor_in_centralizer {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hN : Nat.card N = r)
    (honce : ¬ r^2 ∣ Nat.card G) {x : G} (hx : orderOf x = p*r) :
    p ∣ Nat.card (centralizer (N : Set G)) := by
  have hrx := has_order_power hp.pos hx
  have hpx := has_order_power hr.pos (hx.trans (Nat.mul_comm _ _))
  have hqr := quotient_coprime N hr honce (hN ▸ dvd_refl r)
  have hm : x^p ∈ N := mem_of_quotient_coprime N _ (hrx ▸ hqr)
  have hz : zpowers (x^p) = N := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le_of_mem hm)
    rw [Nat.card_zpowers, hrx, hN]
  have hh : x^r ∈ centralizer (N : Set G) := by
    apply mem_centralizer_iff.mpr
    intro y hy
    rw [← hz] at hy
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hy
    exact (((Commute.refl x).pow_pow p r).zpow_left k).eq
  let v : centralizer (N : Set G) := ⟨x^r,hh⟩
  have ho : orderOf v = p := by rw [← Subgroup.orderOf_coe]; exact hpx
  exact ho ▸ orderOf_dvd_natCard v

/-- A normal subgroup of prime order r forces a triple from the three pair orders.
No reality assumption or parity assumption is needed. -/
theorem normal_prime_triangle {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (hqr : q ≠ r) (hN : Nat.card N = r)
    (hpo : ¬ p^2 ∣ Nat.card G) (hqo : ¬ q^2 ∣ Nat.card G) (hro : ¬ r^2 ∣ Nat.card G)
    {a b c : G} (ha : orderOf a = p*q) (hb : orderOf b = q*r) (hc : orderOf c = r*p) :
    ∃ g : G, orderOf g = p*q*r := by
  let D := centralizer (N : Set G)
  have hpd := factor_in_centralizer N hp hr hN hro (hc.trans (Nat.mul_comm _ _))
  have hqd := factor_in_centralizer N hq hr hN hro hb
  have hd : a ∈ D := mem_of_quotient_coprime D a (ha ▸
    (quotient_coprime D hp hpo hpd).mul_left (quotient_coprime D hq hqo hqd))
  have ihr := has_order_power hq.pos hb
  have hn : b^q ∈ N := mem_of_quotient_coprime N _ (ihr ▸
    quotient_coprime N hr hro (hN ▸ dvd_refl r))
  have hcomm : Commute a (b^q) := (mem_centralizer_iff.mp hd _ hn).symm
  have hcop : (orderOf a).Coprime (orderOf (b^q)) := by
    rw [ha,ihr]
    exact ((Nat.coprime_primes hp hr).mpr hpr).mul_left ((Nat.coprime_primes hq hr).mpr hqr)
  exact ⟨_, (hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop).trans (by rw [ha,ihr])⟩

private lemma normal_prime_from_abelian {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    {p : ℕ} (hp : p.Prime) (hpa : p ∣ Nat.card A) (hpo : ¬ p^2 ∣ Nat.card G) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let P : Sylow p A := default
  letI : (P : Subgroup A).Characteristic := P.characteristic_of_normal (by infer_instance)
  refine ⟨(P : Subgroup A).map A.subtype, inferInstance, ?_⟩
  rw [Subgroup.card_map_of_injective A.subtype_injective]
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hpos := P.dvd_card_of_dvd_card hpa
  have htotal := P.1.card_subgroup_dvd_card.trans A.card_subgroup_dvd_card
  change Nat.card ↥P.toSubgroup ∣ Nat.card G at htotal
  change Nat.card ↥P.toSubgroup = p^e at he
  change p ∣ Nat.card ↥P.toSubgroup at hpos
  rw [he] at htotal hpos ⊢
  rcases e with _|e
  · simp [hp.not_dvd_one] at hpos
  · rcases e with _|e
    · simp
    · exact (hpo ((pow_dvd_pow _ (by omega : 2 ≤ e+2)).trans htotal)).elim

private lemma quotient_preserves_order {G : Type*} [Group G] [Finite G] (A : Subgroup G)
    [A.Normal] (x : G) (hcop : (orderOf x).Coprime (Nat.card A)) :
    orderOf (QuotientGroup.mk' A x) = orderOf x := by
  let f := QuotientGroup.mk' A
  let n := orderOf (f x)
  have hm : x^n ∈ A := (QuotientGroup.eq_one_iff _).mp (by
    change f (x^n) = 1; rw [map_pow]; exact pow_orderOf_eq_one _)
  let y : A := ⟨x^n, hm⟩
  have hd : orderOf (x^n) ∣ Nat.card A := by
    change orderOf (y : G) ∣ Nat.card A
    rw [Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard y
  exact Nat.dvd_antisymm (orderOf_map_dvd f x)
    (orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hcop (orderOf_pow_dvd n) hd)))

private lemma quotient_lift_order {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {m : ℕ} (w : G ⧸ N) (hw : orderOf w = m) :
    ∃ g : G, orderOf g = m := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N w
  have hd : m ∣ orderOf x := hw ▸ orderOf_map_dvd (QuotientGroup.mk' N) x
  exact ⟨_, orderOf_pow_orderOf_div (orderOf_pos x).ne' hd⟩

private lemma abelian_normal_exists {G : Type*} [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] : ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A ≠ ⊥ := by
  classical
  obtain ⟨hex⟩ := (inferInstance : Group.IsSolvable G)
  let k := Nat.find hex
  have hk : derivedSeries G k = ⊥ := Nat.find_spec hex
  have hk0 : k ≠ 0 := by intro he; rw [he,derivedSeries_zero] at hk; exact top_ne_bot hk
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨derivedSeries G j, inferInstance, ?_, ?_⟩
  · apply Subgroup.commutator_self_eq_bot_iff.mp
    simpa only [hj, derivedSeries_succ] using hk
  · exact Nat.find_min hex (show j < k by omega)

/-- The existence of an element conjugate to its inverse passes to every quotient. -/
private lemma real_image {G H : Type} [Group G] [Group H] (f : G →* H) {x : G}
    (hx : IsReal x) : IsReal (f x) := by
  obtain ⟨b,hb⟩ := hx
  exact ⟨f b, by simpa using congrArg f hb⟩

private def NoAbelianNormal (G : Type) [Group G] : Prop :=
  ∀ A : Subgroup G, A.Normal → IsMulCommutative A → A = ⊥

private def PairOrders (realRequired : Prop) (G : Type) [Group G] (p q r : ℕ) : Prop :=
  (∃ a : G, orderOf a = p*q ∧ (realRequired → IsReal a)) ∧
  (∃ b : G, orderOf b = q*r ∧ (realRequired → IsReal b)) ∧
  (∃ c : G, orderOf c = r*p ∧ (realRequired → IsReal c))

private lemma reduce_normal (realRequired : Prop) (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (G₀ : Type) [Group G₀]
    (finish : ∀ (K : Type) [Group K] [Finite K], (∃ f : G₀ →* K, Function.Surjective f) →
      NoAbelianNormal K → (¬ p^2 ∣ Nat.card K) → (¬ q^2 ∣ Nat.card K) → (¬ r^2 ∣ Nat.card K) →
      PairOrders realRequired K p q r → ∃ g : K, orderOf g = p*q*r)
    (size : ℕ) : ∀ (G : Type) [Group G] [Finite G], Nat.card G = size →
      (∃ f : G₀ →* G, Function.Surjective f) →
      (¬ p^2 ∣ Nat.card G) → (¬ q^2 ∣ Nat.card G) → (¬ r^2 ∣ Nat.card G) →
      PairOrders realRequired G p q r → ∃ g : G, orderOf g = p*q*r := by
  induction size using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn hsur hpo hqo hro pairs
    classical
    by_cases empty : NoAbelianNormal G
    · exact finish G hsur empty hpo hqo hro pairs
    obtain ⟨a,ha,har⟩ := pairs.1
    obtain ⟨b,hb,hbr⟩ := pairs.2.1
    obtain ⟨c,hc,hcr⟩ := pairs.2.2
    unfold NoAbelianNormal at empty
    push Not at empty
    obtain ⟨A,hA,hcomm,hne⟩ := empty
    letI : A.Normal := hA
    letI : IsMulCommutative A := hcomm
    by_cases dp : p ∣ Nat.card A
    · obtain ⟨N,hN,hnp⟩ := normal_prime_from_abelian A hp dp hpo
      letI : N.Normal := hN
      obtain ⟨g,hg⟩ := normal_prime_triangle N hq hr hp hpq.symm hrp hnp hqo hro hpo hb hc ha
      exact ⟨g, hg.trans (by ac_rfl)⟩
    by_cases dq : q ∣ Nat.card A
    · obtain ⟨N,hN,hnq⟩ := normal_prime_from_abelian A hq dq hqo
      letI : N.Normal := hN
      obtain ⟨g,hg⟩ := normal_prime_triangle N hr hp hq hqr.symm hpq hnq hro hpo hqo hc ha hb
      exact ⟨g, hg.trans (by ac_rfl)⟩
    by_cases dr : r ∣ Nat.card A
    · obtain ⟨N,hN,hnr⟩ := normal_prime_from_abelian A hr dr hro
      letI : N.Normal := hN
      exact normal_prime_triangle N hp hq hr hrp.symm hqr hnr hpo hqo hro ha hb hc
    have lt : Nat.card (G ⧸ A) < n := by
      rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup A]
      simpa using (Nat.mul_lt_mul_of_pos_left ((Subgroup.one_lt_card_iff_ne_bot A).mpr hne) (Nat.card_pos (α := G ⧸ A)))
    obtain ⟨f,hf⟩ := hsur
    let π := QuotientGroup.mk' A
    have mapOrder (k l : ℕ) (hkc : k.Coprime (Nat.card A)) (hlc : l.Coprime (Nat.card A))
        (x : G) (hx : orderOf x=k*l) : orderOf (π x)=k*l :=
      (quotient_preserves_order A _ (hx ▸ hkc.mul_left hlc)).trans hx
    have cp := hp.coprime_iff_not_dvd.mpr dp
    have cq := hq.coprime_iff_not_dvd.mpr dq
    have cr := hr.coprime_iff_not_dvd.mpr dr
    have dvd := A.card_quotient_dvd_card
    obtain ⟨w, hw⟩ := ih _ lt (G ⧸ A) rfl
      ⟨π.comp f, (QuotientGroup.mk'_surjective A).comp hf⟩
      (fun h => hpo (h.trans dvd)) (fun h => hqo (h.trans dvd)) (fun h => hro (h.trans dvd))
      ⟨⟨π a, mapOrder _ _ cp cq a ha, fun h => real_image π (har h)⟩,
       ⟨π b, mapOrder _ _ cq cr b hb, fun h => real_image π (hbr h)⟩,
       ⟨π c, mapOrder _ _ cr cp c hc, fun h => real_image π (hcr h)⟩⟩
    exact quotient_lift_order A w hw

/-- Pairwise element orders suffice in every finite solvable group. -/
theorem solvable_triangle (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (hpo : ¬ p^2 ∣ Nat.card G) (hqo : ¬ q^2 ∣ Nat.card G) (hro : ¬ r^2 ∣ Nat.card G)
    (a b c : G) (ha : orderOf a = p*q) (hb : orderOf b = q*r) (hc : orderOf c = r*p) :
    ∃ g : G, orderOf g = p*q*r := by
  apply reduce_normal False p q r hp hq hr hpq hqr hrp G _ _ G rfl
    ⟨MonoidHom.id G, Function.surjective_id⟩ hpo hqo hro
    ⟨⟨a,ha,False.elim⟩,⟨b,hb,False.elim⟩,⟨c,hc,False.elim⟩⟩
  intro K _ _ sur noA _ _ _ pairs
  obtain ⟨f,hf⟩ := sur
  letI : Group.IsSolvable K := Group.isSolvable_of_surjective hf
  obtain ⟨a,ha,_⟩ := pairs.1
  have hne : a ≠ 1 := by
    intro he
    rw [he, orderOf_one] at ha
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  letI : Nontrivial K := ⟨a,1,hne⟩
  obtain ⟨N,hN,comm,nontriv⟩ := abelian_normal_exists (G := K)
  exact (nontriv (noA N hN comm)).elim


/-- The simple groups with no nontrivial abelian normal subgroup. -/
def H1 : Prop := ∀ (G : Type) [Group G] [Fintype G],
  (∀ A : Subgroup G, A.Normal → IsMulCommutative A → A = ⊥) →
  IsSimpleGroup G → ∀ (p q r : ℕ),
  p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
  DividesOnce G p → DividesOnce G q → DividesOnce G r →
  (∃ a : G, orderOf a = p*q ∧ IsReal a) →
  (∃ b : G, orderOf b = q*r ∧ IsReal b) →
  (∃ c : G, orderOf c = r*p ∧ IsReal c) →
  ∃ g : G, orderOf g = p*q*r

/-- Groups with trivial solvable radical that are not simple. -/
def H2 : Prop := ∀ (G : Type) [Group G] [Fintype G],
  (∀ A : Subgroup G, A.Normal → IsMulCommutative A → A = ⊥) →
  (¬ IsSimpleGroup G) → ∀ (p q r : ℕ),
  p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
  DividesOnce G p → DividesOnce G q → DividesOnce G r →
  (∃ a : G, orderOf a = p*q ∧ IsReal a) →
  (∃ b : G, orderOf b = q*r ∧ IsReal b) →
  (∃ c : G, orderOf c = r*p ∧ IsReal c) →
  ∃ g : G, orderOf g = p*q*r

theorem main : H1 → H2 → type_of% @OMA.S_mo_439695.main := by
  intro simple nonsimple G _ _ p q r hp hq hr op oq orr hpq hqr hrp dp dq dr pa pb pc
  obtain ⟨a,ha,ac⟩ := pa
  obtain ⟨b,hb,bc⟩ := pb
  obtain ⟨c,hc,cc⟩ := pc
  apply reduce_normal True p q r hp hq hr hpq hqr hrp G _ _ G rfl
    ⟨MonoidHom.id G, Function.surjective_id⟩
    (by simpa [Nat.card_eq_fintype_card] using dp.2)
    (by simpa [Nat.card_eq_fintype_card] using dq.2)
    (by simpa [Nat.card_eq_fintype_card] using dr.2)
    ⟨⟨a,ha,fun _ => ac⟩,⟨b,hb,fun _ => bc⟩,⟨c,hc,fun _ => cc⟩⟩
  intro K _ _ _ noA xp xq xr pairs
  letI := Fintype.ofFinite K
  obtain ⟨x,hx,hxr⟩ := pairs.1
  obtain ⟨y,hy,hyr⟩ := pairs.2.1
  obtain ⟨z,hz,hzr⟩ := pairs.2.2
  have hd (s t : ℕ) (v : K) (h : orderOf v = s*t) (once : ¬ s^2 ∣ Nat.card K) :
      DividesOnce K s := by
    refine ⟨?_, by simpa [Nat.card_eq_fintype_card] using once⟩
    exact (dvd_mul_right s t).trans (h ▸ orderOf_dvd_card (x := v))
  have arg := show
    (∃ x : K, orderOf x = p*q ∧ IsReal x) ∧
    (∃ y : K, orderOf y = q*r ∧ IsReal y) ∧
    (∃ z : K, orderOf z = r*p ∧ IsReal z) from
    ⟨⟨x,hx,hxr trivial⟩, ⟨y,hy,hyr trivial⟩, ⟨z,hz,hzr trivial⟩⟩
  by_cases hs : IsSimpleGroup K
  · exact simple K noA hs p q r hp hq hr op oq orr hpq hqr hrp (hd _ _ _ hx xp)
      (hd _ _ _ hy xq) (hd _ _ _ hz xr) arg.1 arg.2.1 arg.2.2
  · exact nonsimple K noA hs p q r hp hq hr op oq orr hpq hqr hrp (hd _ _ _ hx xp)
      (hd _ _ _ hy xq) (hd _ _ _ hz xr) arg.1 arg.2.1 arg.2.2

end OMA.R_mo_439695_R1

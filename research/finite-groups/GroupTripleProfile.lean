import OMAStatements.S_mo_314068

namespace GroupTripleProfile
open OMA.S_mo_314068

private def shift {G : Type} [Group G] [DecidableEq G] (g : G) (A : Finset G) := A.image (g*·)

private def tri {X : Type} [Group X] [DecidableEq X] (a b : X) : Finset X := {1,a,b}
private def hits {X : Type} [Group X] [DecidableEq X] (q : X) (A : Finset X) := (shift q A ∩ A).card

private theorem hits_filter {X : Type} [Group X] [DecidableEq X] (q : X) (A : Finset X) :
    hits q A=(A.filter (fun x => q*x ∈ A)).card := by
  have e : (A.filter (fun x => q*x∈A)).image (q*·)=shift q A ∩ A := by
    ext t
    constructor
    · rintro h
      obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp m
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx,hy⟩
    · rintro h
      obtain ⟨m,tA⟩ := Finset.mem_inter.mp h
      obtain ⟨x,xA,eq⟩ := Finset.mem_image.mp m
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨xA,eq.symm ▸ tA⟩,eq⟩
  rw [hits,← e,Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]

private theorem extra_iff {X : Type} [Group X] [DecidableEq X] {q x : X} {A : Finset X}
    (hx : x∈A) (hq : q*x∈A) :
    hits q A≠1 ↔ ∃ t ∈ A, t≠x ∧ q*t∈A := by
  rw [hits_filter]
  let B := A.filter (fun t => q*t∈A)
  have member : x∈B := Finset.mem_filter.mpr ⟨hx,hq⟩
  constructor
  · intro h
    by_contra! no
    have eq : B={x} := by
      ext t
      simp only [Finset.mem_singleton]
      constructor
      · intro mem
        obtain ⟨tA,m⟩ := Finset.mem_filter.mp mem
        by_contra ne
        exact no t tA ne m
      · rintro rfl
        exact member
    exact h (show B.card=1 by rw [eq,Finset.card_singleton])
  · rintro ⟨t,ht,ne,m⟩ one
    obtain ⟨z,eq⟩ := Finset.card_eq_one.mp one
    have tm : t ∈ B := Finset.mem_filter.mpr ⟨ht,m⟩
    change B={z} at eq
    rw [eq,Finset.mem_singleton] at member tm
    exact ne (tm.trans member.symm)

private theorem tri_card {X : Type} [Group X] [DecidableEq X] {a b : X} (ha : a≠1) (hb : b≠1) (hab : a≠b) :
    (tri a b).card=3 := by simp [tri,Ne.symm ha,Ne.symm hb,hab]

private theorem edge_first {X : Type} [Group X] [DecidableEq X] {a b : X}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) :
    hits a (tri a b)≠1 ↔ (a^2=1 ∨ a*b=1 ∨ a^2=b) := by
  rw [extra_iff (x := 1) (by simp [tri]) (by simp [tri])]
  simp only [tri,Finset.mem_insert,Finset.mem_singleton]
  have aa : a*a≠a := fun h => ha (mul_right_cancel (h.trans (one_mul a).symm))
  have ab : a*b≠a := fun h => hb (mul_left_cancel (h.trans (mul_one a).symm))
  have ab' : a*b≠b := fun h => ha (mul_right_cancel (h.trans (one_mul b).symm))
  rw [sq]
  aesop


/-- A normalized triple that has no singleton intersection with any left translate
has commuting nonidentity entries. -/
theorem commute_of_no_singleton {G : Type} [Group G] [DecidableEq G] {a b : G}
    (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (h : ¬ IsGood ({1,a,b} : Finset G) 3 2) : Commute a b := by
  have hn (g : G) : hits g (tri a b) ≠ 1 := by
    intro he
    exact h ⟨tri_card ha hb hab,g,by change hits g (tri a b)+2=3; omega⟩
  have A := (edge_first ha hb hab).mp (hn a)
  have B := hn b
  rw [show tri a b=tri b a by ext; simp [tri,or_comm,or_left_comm]] at B
  have C := (edge_first hb ha hab.symm).mp B
  rcases A with aa|ab|aa
  · rcases C with bb|ba|bb
    · have ai : a⁻¹=a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using aa : a*a=1)
      have bi : b⁻¹=b := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using bb : b*b=1)
      let g := b*a
      have ga : g*a=b := by simp [g,mul_assoc,← pow_two,aa]
      have gn : g≠1 := by
        intro he
        rw [he,one_mul] at ga
        exact hab ga
      have ex := (extra_iff (q:=g) (x:=a) (A:=tri a b) (by simp [tri]) (by simp [tri,ga])).mp (hn g)
      obtain ⟨x,hx,hxa,hgx⟩ := ex
      simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx hgx
      rcases hx with h1|h2|h3
      · rw [h1,mul_one] at hgx
        rcases hgx with e|e|e
        · exact (gn e).elim
        · exact (hb (mul_right_cancel (show b*a=1*a from e.trans (one_mul a).symm))).elim
        · exact (ha (mul_left_cancel (show b*a=b*1 from e.trans (mul_one b).symm))).elim
      · exact (hxa h2).elim
      · rw [h3] at hgx
        rcases hgx with e|e|e
        · have z : g=b := by simpa only [bi] using (eq_inv_of_mul_eq_one_left e)
          exact (ha (mul_left_cancel (show b*a=b*1 from z.trans (mul_one b).symm))).elim
        · change a*b=b*a
          calc
            a*b = (g*b)*b := by rw [e]
            _ = b*a := by simp [g,mul_assoc,← pow_two,bb]
        · exact (gn (mul_right_cancel (e.trans (one_mul b).symm))).elim
    · have eq := inv_eq_of_mul_eq_one_right ba
      rw [← eq]
      show b⁻¹*b=b*b⁻¹; simp
    · rw [← bb]
      exact (Commute.refl b).pow_left 2
  · have eq := inv_eq_of_mul_eq_one_right ab
    rw [← eq]
    show a*a⁻¹=a⁻¹*a; simp
  · rw [← aa]
    exact (Commute.refl a).pow_right 2


private theorem shift_size {G : Type} [Group G] [DecidableEq G] (g : G) (A : Finset G) : (shift g A).card=A.card :=
  Finset.card_image_of_injective A (fun _ _ h => mul_left_cancel h)

private theorem inv_loss {G : Type} [Group G] [DecidableEq G] (g : G) (A : Finset G) :
    (A \ shift g⁻¹ A).card=(A \ shift g A).card := by
  have eq : shift g (shift g⁻¹ A)=A := by
    unfold shift
    rw [Finset.image_image]
    simpa only [Function.comp_def,mul_inv_cancel_left,Finset.image_id']
  have img : shift g (A \ shift g⁻¹ A)=shift g A \ A := by
    rw [shift,Finset.image_sdiff _ _ (fun _ _ h => mul_left_cancel h)]
    change _=shift g A \ A
    rw [show (shift g⁻¹ A).image (g*·)=A from eq]
    rfl
  have H := shift_size g (A \ shift g⁻¹ A)
  rw [img] at H
  have h1 := Finset.card_sdiff_add_card_inter (shift g A) A
  have h2 := Finset.card_sdiff_add_card_inter A (shift g A)
  rw [Finset.inter_comm] at h1
  rw [shift_size] at h1
  omega

private theorem hits_inv {X : Type} [Group X] [DecidableEq X] (q : X) (A : Finset X) :
    hits q⁻¹ A=hits q A := by
  have a := Finset.card_sdiff_add_card_inter A (shift q⁻¹ A)
  have b := Finset.card_sdiff_add_card_inter A (shift q A)
  rw [Finset.inter_comm] at a b
  unfold hits
  have := inv_loss q A
  omega

private theorem edge_last {X : Type} [Group X] [DecidableEq X] {a b : X}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) (hc : Commute a b) :
    hits (b/a) (tri a b)≠1 ↔ (b^2=a^2 ∨ a^2=b ∨ b^2=a) := by
  rw [extra_iff (x := a) (by simp [tri]) (by simp [tri])]
  have prod : b/a*b=b^2/a := by rw [div_eq_mul_inv, mul_assoc, hc.inv_left.eq, ← mul_assoc,sq,div_eq_mul_inv]
  have v1 : b^2≠b*a := by rw [sq];exact fun h => hab (mul_left_cancel h).symm
  have v2 : b≠b*a := fun h => ha (mul_left_cancel ((mul_one b).trans h)).symm
  simp only [tri,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨t,mem,diff,H⟩
    rcases mem with rfl|rfl|rfl
    · simp only [mul_one,div_eq_iff_eq_mul,one_mul] at H
      simp only [sq]
      aesop
    · exact (diff rfl).elim
    · rw [prod] at H
      simp only [div_eq_iff_eq_mul,one_mul,← sq] at H
      aesop
  · rintro (h|h|h)
    · refine ⟨b,by simp,Ne.symm hab,Or.inr (Or.inl ?_)⟩
      rw [prod,div_eq_iff_eq_mul,h,sq]
    · refine ⟨1,Or.inl rfl,Ne.symm ha,Or.inr (Or.inl ?_)⟩
      rw [mul_one,div_eq_iff_eq_mul,← h,sq]
    · refine ⟨b,by simp,Ne.symm hab,Or.inl ?_⟩
      rw [prod,div_eq_iff_eq_mul,h,one_mul]

private theorem tri_no_single {X : Type} [Group X] [DecidableEq X] {a b : X}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) (hc : Commute a b) :
    (¬ IsGood (tri a b) 3 2) ↔
      (a^2=1 ∨ a*b=1 ∨ a^2=b) ∧ (b^2=1 ∨ a*b=1 ∨ b^2=a) ∧ (b^2=a^2 ∨ a^2=b ∨ b^2=a) := by
  let T := tri a b
  have complete : (¬ IsGood T 3 2) ↔ ∀ q, hits q T≠1 := by
    simp only [IsGood,tri_card ha hb hab, true_and,not_exists]
    constructor
    · intro h q eq
      exact h ⟨tri_card ha hb hab,q,by change hits q T+2=3;omega⟩
    · rintro h ⟨_,q,eq⟩
      change hits q T+2=3 at eq
      exact h q (by omega)
  have perm : tri a b = tri b a := by ext;simp [tri,or_comm,or_left_comm]
  have A := edge_first ha hb hab
  have B := edge_first hb ha (Ne.symm hab)
  rw [← perm,hc.eq.symm] at B
  have C := edge_last ha hb hab hc
  rw [complete,← A,← B,← C]
  constructor
  · exact fun h => ⟨h a,h b,h (b/a)⟩
  · rintro ⟨hA,hB,hC⟩ q one
    have pos : 0 < (shift q T ∩ T).card := by change 0<hits q T;omega
    obtain ⟨y,both⟩ := Finset.card_pos.mp pos
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp both).1
    have hy := (Finset.mem_inter.mp both).2
    have qeq : q=y/z := by rw [← eq,mul_div_cancel_right]
    have ia : hits a⁻¹ T≠1 := (hits_inv a T).symm ▸ hA
    have ib : hits b⁻¹ T≠1 := (hits_inv b T).symm ▸ hB
    have ic : hits (a/b) T≠1 := by rw [← inv_div];simpa only [hits_inv] using hC
    have id : hits (1:X) T≠1 := by simp only [hits,shift,one_mul,Finset.image_id',Finset.inter_self];rw [tri_card ha hb hab];decide
    clear A B C
    change hits a T ≠ 1 at hA
    change hits b T ≠ 1 at hB
    change hits (b/a) T ≠ 1 at hC
    rw [qeq] at one
    simp only [T,tri,Finset.mem_insert,Finset.mem_singleton] at hz hy
    rcases hz with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp_all only [div_self',one_div,div_one]

private theorem ord_three {X : Type} [Group X] {a : X} (ne : a≠1) (pow : a^3=1) : orderOf a=3 := by
  have d := orderOf_dvd_of_pow_eq_one pow
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp d).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))

private theorem ord_four {X : Type} [Group X] {a : X} (ne : a^2≠1) (pow : a^4=1) : orderOf a=4 := by
  have d := orderOf_dvd_of_pow_eq_one pow
  have nd : ¬orderOf a ∣ 2 := fun h => ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have bound := Nat.le_of_dvd (by decide : 0 < 4) d
  generalize h : orderOf a=k at *
  interval_cases k <;> norm_num at *

private theorem tri_classes {X : Type} [Group X] [DecidableEq X] {a b : X}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) (hc : Commute a b) :
    (¬ IsGood (tri a b) 3 2) ↔
    (a^2=1 ∧ b^2=1) ∨ (orderOf a=3 ∧ b=a⁻¹) ∨ (orderOf a=4 ∧ b=a⁻¹) ∨
    (orderOf a=4 ∧ b=a^2) ∨ (orderOf b=4 ∧ a=b^2) := by
  rw [tri_no_single ha hb hab hc]
  have fourth {v : X} : v^2*v^2=v^4 := by rw [← pow_add]
  have cube {v : X} : v^2*v=v^3 := by rw [← pow_succ]
  constructor
  · rintro ⟨A,B,C⟩
    by_cases inverse : a*b=1
    · have inv : b=a⁻¹ := (inv_eq_of_mul_eq_one_right inverse).symm
      have ab : b*a=1 := by rwa [hc.eq.symm]
      have sa : a^2≠1 := by
        intro sq
        have self : a=a⁻¹ := (inv_eq_of_mul_eq_one_right (by simpa [pow_two] using sq : a*a=1)).symm
        exact hab (self.trans inv.symm)
      have d : b^2*a^2=1 := by rw [inv,inv_pow,inv_mul_cancel]
      rcases C with same|s|s
      · exact Or.inr (Or.inr (Or.inl ⟨ord_four sa (by rw [← fourth,← same];simpa only [same] using d),inv⟩))
      · exact Or.inr (Or.inl ⟨ord_three ha (by rw [← cube,s,ab]),inv⟩)
      · exact Or.inr (Or.inl ⟨ord_three ha (by rw [← cube,((Commute.refl a).pow_left 2).eq,← s];simpa only [s] using d),inv⟩)
    · rcases A with s|contra|s
      · rcases B with t|contra'|t
        · exact Or.inl ⟨s,t⟩
        · contradiction
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ord_four (t ▸ ha) (by rw [← fourth,t,← sq,s]),t.symm⟩)))
      · contradiction
      · rcases B with t|contra'|t
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ord_four (s ▸ hb) (by rw [← fourth,s,← sq,t]),s.symm⟩)))
        · contradiction
        · exfalso
          apply inverse
          have eq : a^3*a=1*a := by rw [← pow_succ,← fourth,s,← sq,t,one_mul]
          have z := mul_right_cancel eq
          rw [← s,((Commute.refl a).pow_right 2).eq,cube,z]
  · rintro (⟨s,t⟩|⟨e,inv⟩|⟨e,inv⟩|⟨e,s⟩|⟨e,s⟩)
    · exact ⟨Or.inl s,Or.inl t,Or.inl (t.trans s.symm)⟩
    · have p : a^3=1 := e ▸ pow_orderOf_eq_one a
      have i : a*b=1 := by rw [inv,mul_inv_cancel]
      have y : a^2=b := mul_right_cancel (b := a) (by rw [cube,p,inv,inv_mul_cancel])
      exact ⟨Or.inr (Or.inl i),Or.inr (Or.inl i),Or.inr (Or.inl y)⟩
    · have p : a^4=1 := e ▸ pow_orderOf_eq_one a
      have i : a*b=1 := by rw [inv,mul_inv_cancel]
      have y : b^2=a^2 := mul_right_cancel (b := a^2) (by rw [fourth,p,inv,inv_pow,inv_mul_cancel])
      exact ⟨Or.inr (Or.inl i),Or.inr (Or.inl i),Or.inl y⟩
    · have p : a^4=1 := e ▸ pow_orderOf_eq_one a
      have t : b^2=1 := by rw [s,sq,fourth,p]
      exact ⟨Or.inr (Or.inr s.symm),Or.inl t,Or.inr (Or.inl s.symm)⟩
    · have p : b^4=1 := e ▸ pow_orderOf_eq_one b
      have t : a^2=1 := by rw [s,sq,fourth,p]
      exact ⟨Or.inl t,Or.inr (Or.inr s.symm),Or.inr (Or.inr s.symm)⟩

/-- Complete classification of normalized triples without a singleton translate intersection. -/
theorem exceptional_triple {G : Type} [Group G] [DecidableEq G] {a b : G}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) :
    (¬IsGood ({1,a,b} : Finset G) 3 2) ↔
    (a^2=1 ∧ b^2=1 ∧ Commute a b) ∨ (orderOf a=3 ∧ b=a⁻¹) ∨
    (orderOf a=4 ∧ b=a⁻¹) ∨ (orderOf a=4 ∧ b=a^2) ∨ (orderOf b=4 ∧ a=b^2) := by
  constructor
  · intro h
    have hc := commute_of_no_singleton ha hb hab h
    have cases := (tri_classes ha hb hab hc).mp h
    tauto
  · intro cases
    have hc : Commute a b := by
      rcases cases with h|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      · exact h.2.2
      · show a*a⁻¹=a⁻¹*a; simp
      · show a*a⁻¹=a⁻¹*a; simp
      · exact (Commute.refl a).pow_right 2
      · exact (Commute.refl b).pow_left 2
    apply (tri_classes ha hb hab hc).mpr
    tauto


noncomputable def exactCount (X : Type) [Group X] [Fintype X] (r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : X => orderOf x=r)).card

/-- Ordered pairs of distinct commuting involutions; the identity is excluded. -/
noncomputable def involutionPairs (X : Type) [Group X] [Fintype X] : Finset (X × X) := by
  classical
  exact ((Finset.univ.filter (fun a : X => orderOf a=2)).offDiag).filter
    (fun pair => Commute pair.1 pair.2)


private noncomputable def badPairs (X : Type) [Group X] [DecidableEq X] [Fintype X] : Finset (X × X) := by
  classical
  exact Finset.univ.filter (fun p : X × X => p.1≠1 ∧ p.2≠1 ∧ p.1≠p.2 ∧ ¬IsGood (tri p.1 p.2) 3 2)

private theorem badPairs_card (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    (badPairs X).card = (involutionPairs X).card+exactCount X 3+3*exactCount X 4 := by
  classical
  let E (k : ℕ) := Finset.univ.filter (fun x : X => orderOf x=k)
  let D : Fin 5 → Finset (X × X) := ![involutionPairs X,(E 3).image (fun a => (a,a⁻¹)),
    (E 4).image (fun a => (a,a⁻¹)),(E 4).image (fun a => (a,a^2)),(E 4).image (fun a => (a^2,a))]
  let tag : Fin 5 → ℕ × ℕ := ![(2,2),(3,3),(4,4),(4,2),(2,4)]
  have mem (a : X) (k : ℕ) : a ∈ E k ↔ orderOf a=k := by simp [E]
  have s2 {a : X} : orderOf a=2 ↔ a≠1 ∧ a^2=1 := by
    constructor
    · intro h
      refine ⟨fun eq => by simpa [eq] using h,h ▸ pow_orderOf_eq_one a⟩
    · rintro ⟨ne,pow⟩
      exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))
  have fourth {a : X} (ord : orderOf a=4) : orderOf (a^2)=2 := by
    rw [orderOf_pow_of_dvd (by decide : 2≠0) (show 2 ∣ orderOf a by rw [ord];decide),ord]
  have valid {a : X} {k : ℕ} (h : a∈E k) (hk : 2 < k) : a≠1 ∧ a⁻¹≠1 ∧ a≠a⁻¹ := by
    have eq := (mem a k).1 h
    have ne : a≠1 := by intro z;rw [z,orderOf_one] at eq;omega
    refine ⟨ne,inv_ne_one.mpr ne,?_⟩
    intro inv
    have sq : a^2=1 := by rw [pow_two];nth_rw 2 [inv];simp
    have := (s2.mpr ⟨ne,sq⟩).symm.trans eq
    omega
  have colors (i : Fin 5) (u : X×X) (h : u ∈ D i) : (orderOf u.1,orderOf u.2)=tag i := by
    fin_cases i
    · obtain ⟨a,b,_⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp h).1
      exact Prod.ext ((mem _ _).mp a) ((mem _ _).mp b)
    all_goals obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    all_goals first | exact Prod.ext ((mem _ _).mp ha) ((orderOf_inv a).trans ((mem _ _).mp ha))
                    | exact Prod.ext ((mem _ _).mp ha) (fourth ((mem _ _).mp ha))
                    | exact Prod.ext (fourth ((mem _ _).mp ha)) ((mem _ _).mp ha)
  have distinct : Function.Injective tag := by decide
  have dis : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint D := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr (fun u hi hj => ne (distinct ((colors i u hi).symm.trans (colors j u hj))))
  have Eset : badPairs X=Finset.univ.biUnion D := by
    ext u
    obtain ⟨a,b⟩ := u
    constructor
    · intro h
      obtain ⟨ha,hb,diff,bad⟩ := (Finset.mem_filter.mp h).2
      rcases (exceptional_triple ha hb diff).mp bad with h|h|h|h|h
      · exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨(mem _ _).mpr (s2.mpr ⟨ha,h.1⟩),(mem _ _).mpr (s2.mpr ⟨hb,h.2.1⟩),diff⟩,h.2.2⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨1,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,(mem _ _).mpr h.1,Prod.ext rfl h.2.symm⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨2,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,(mem _ _).mpr h.1,Prod.ext rfl h.2.symm⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨3,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,(mem _ _).mpr h.1,Prod.ext rfl h.2.symm⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨4,Finset.mem_univ _,Finset.mem_image.mpr ⟨b,(mem _ _).mpr h.1,Prod.ext h.2.symm rfl⟩⟩
    · intro h
      obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp h
      have pair := colors i (a,b) h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      fin_cases i
      · obtain ⟨ma,mb,ne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp h).1
        have A := s2.mp ((mem _ _).mp ma)
        have B := s2.mp ((mem _ _).mp mb)
        exact ⟨A.1,B.1,ne,(exceptional_triple A.1 B.1 ne).mpr (Or.inl ⟨A.2,B.2,(Finset.mem_filter.mp h).2⟩)⟩
      all_goals obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
      all_goals have org := (mem _ _).mp ht
      · have fEq : a=t := (congrArg Prod.fst he).symm
        have sEq : b=t⁻¹ := (congrArg Prod.snd he).symm
        subst a
        subst b
        obtain ⟨A,B,diff⟩ := valid ht (by decide)
        exact ⟨A,B,diff,(exceptional_triple A B diff).mpr (Or.inr (Or.inl ⟨org,rfl⟩))⟩
      · have fEq : a=t := (congrArg Prod.fst he).symm
        have sEq : b=t⁻¹ := (congrArg Prod.snd he).symm
        subst a
        subst b
        obtain ⟨A,B,diff⟩ := valid ht (by decide)
        exact ⟨A,B,diff,(exceptional_triple A B diff).mpr (Or.inr (Or.inr (Or.inl ⟨org,rfl⟩)))⟩
      · have fEq : a=t := (congrArg Prod.fst he).symm
        have sEq : b=t^2 := (congrArg Prod.snd he).symm
        subst a
        subst b
        have A := (valid ht (by decide)).1
        have B := (s2.mp (fourth org)).1
        have diff : t≠t^2 := by intro e;have N := congrArg orderOf e;rw [fourth org,org] at N;omega
        exact ⟨A,B,diff,(exceptional_triple A B diff).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨org,rfl⟩))))⟩
      · have fEq : a=t^2 := (congrArg Prod.fst he).symm
        have sEq : b=t := (congrArg Prod.snd he).symm
        subst a
        subst b
        have B := (valid ht (by decide)).1
        have A := (s2.mp (fourth org)).1
        have diff : t^2≠t := by intro e;have N := congrArg orderOf e;rw [fourth org,org] at N;omega
        exact ⟨A,B,diff,(exceptional_triple A B diff).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨org,rfl⟩))))⟩
  have i1 : Function.Injective (fun t : X => (t,t⁻¹)) := fun _ _ h => congrArg Prod.fst h
  have i2 : Function.Injective (fun t : X => (t,t^2)) := fun _ _ h => congrArg Prod.fst h
  have i3 : Function.Injective (fun t : X => (t^2,t)) := fun _ _ h => congrArg Prod.snd h
  rw [Eset,Finset.card_biUnion dis]
  simp only [Fin.sum_univ_succ,D,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.offDiag_card,
    Finset.card_image_of_injective _ i1,Finset.card_image_of_injective _ i2,
    Finset.card_image_of_injective _ i3,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
  change _=(involutionPairs X).card+(E 3).card+3*(E 4).card
  omega


private noncomputable def badTriples (X : Type) [Group X] [Fintype X] [DecidableEq X] : Finset (Finset X) := by
  classical
  exact (Finset.univ.powersetCard 3).filter (fun A : Finset X => ¬ IsGood A 3 2)

private theorem badTriples_good (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    (badTriples X).card+goodCount X 3 2=(Fintype.card X).choose 3 := by
  classical
  let B := (Finset.univ : Finset X).powersetCard 3
  have E : B.filter (fun A => IsGood A 3 2)=((Finset.univ : Finset (Finset X)).filter (fun A => IsGood A 3 2)) := by
    ext A
    simp only [B,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,Finset.mem_univ]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have H := B.card_filter_add_card_filter_not (fun A => IsGood A 3 2)
  rw [E] at H
  change goodCount X 3 2 + (badTriples X).card = B.card at H
  rw [Nat.add_comm,H,Finset.card_powersetCard,Finset.card_univ]

private def rightSet {X : Type} [Group X] (x : X) (A : Finset X) := A.map (Equiv.mulRight x).toEmbedding

private theorem right_good {X : Type} [Group X] [DecidableEq X] (x : X) (A : Finset X) (m i : ℕ) :
    IsGood (rightSet x A) m i ↔ IsGood A m i := by
  have E (g : X) : shift g (rightSet x A)=(shift g A).map (Equiv.mulRight x).toEmbedding := by
    simp only [shift,rightSet,Finset.map_eq_image,Finset.image_image,Function.comp_def,Equiv.coe_toEmbedding,Equiv.coe_mulRight,mul_assoc]
  unfold IsGood
  simp only [rightSet,Finset.card_map]
  apply and_congr_right
  intro _
  apply exists_congr
  intro g
  change ((shift g (rightSet x A)) ∩ rightSet x A).card+i=m ↔ _
  rw [E,rightSet,← Finset.map_inter,Finset.card_map]
  rfl

private theorem right_tri {X : Type} [Group X] [DecidableEq X] (x a b : X) :
    rightSet x (tri a b)={x,a*x,b*x} := by simp [rightSet,tri]

private theorem normalized_triples (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    6*(badTriples X).card=Fintype.card X*(badPairs X).card := by
  classical
  let B := badTriples X
  have mark : (B.sigma (fun A => A.offDiag)).card=6*B.card := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _A ∈ B, 6 := by
        apply Finset.sum_congr rfl
        intro A h
        have sz := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
        rw [Finset.offDiag_card,sz]
      _ = _ := by simp [Nat.mul_comm]
  let funA (v : X × (X × X)) : (A : Finset X) × (X × X) :=
    ⟨rightSet v.1 (tri v.2.1 v.2.2),(v.1,v.2.1*v.1)⟩
  have bij : ((Finset.univ : Finset X) ×ˢ badPairs X).card=(B.sigma (fun A => A.offDiag)).card := by
    apply Finset.card_bij (fun v _ => funA v)
    · rintro ⟨x,a,b⟩ hv
      obtain ⟨ha,hb,ab,bad⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hv).2).2
      change a≠1 at ha
      change b≠1 at hb
      change a≠b at ab
      have ne : x≠a*x := fun e => ha (mul_right_cancel (e.symm.trans (one_mul x).symm))
      apply Finset.mem_sigma.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
        · change (rightSet x (tri a b)).card=3
          simpa [rightSet] using tri_card ha hb ab
        · exact fun g => bad ((right_good x (tri a b) 3 2).mp g)
      · apply Finset.mem_offDiag.mpr
        change x∈rightSet x (tri a b) ∧ a*x∈rightSet x (tri a b) ∧ x≠a*x
        simp [right_tri,ne]
    · rintro ⟨x,a,b⟩ hp ⟨y,c,d⟩ hq eq
      have xy : x=y := congrArg (fun v : (A : Finset X) × (X × X) => v.2.1) eq
      subst y
      have ac : a=c := mul_right_cancel (congrArg (fun v : (A : Finset X) × (X × X) => v.2.2) eq : a*x=c*x)
      subst c
      have sets : rightSet x (tri a b)=rightSet x (tri a d) := congrArg Sigma.fst eq
      rw [right_tri,right_tri] at sets
      obtain ⟨_,hb,ab,_⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      have mb : b*x ∈ ({x,a*x,d*x} : Finset X) := sets ▸ (by simp : b*x ∈ ({x,a*x,b*x} : Finset X))
      rcases Finset.mem_insert.mp mb with same|m
      · exact (hb (mul_right_cancel (same.trans (one_mul x).symm))).elim
      · rcases Finset.mem_insert.mp m with same|same
        · exact (ab (mul_right_cancel same.symm)).elim
        · have e : b=d := mul_right_cancel (Finset.mem_singleton.mp same)
          rw [e]
    · rintro ⟨A,x,y⟩ h
      obtain ⟨inB,edge⟩ := Finset.mem_sigma.mp h
      obtain ⟨xm,ym,ne⟩ := Finset.mem_offDiag.mp edge
      change x∈A at xm
      change y∈A at ym
      change x≠y at ne
      have sz : A.card=3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp inB).1).2
      have base : ({x,y}:Finset X).card=2 := Finset.card_pair ne
      obtain ⟨z,zm,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({x,y}:Finset X)) (t := A) (by omega)
      have zx : z≠x := fun eq => out (eq ▸ Finset.mem_insert_self ..)
      have zy : z≠y := fun eq => out (eq ▸ by simp)
      have sets : ({x,y,z}:Finset X)=A := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          simp only [Finset.mem_insert,Finset.mem_singleton] at hu
          rcases hu with rfl|rfl|rfl <;> assumption
        · simp [sz,ne,Ne.symm zx,Ne.symm zy]
      let a := y/x
      let b := z/x
      have ax : a*x=y := div_mul_cancel ..
      have bx : b*x=z := div_mul_cancel ..
      have ha : a≠1 := fun eq => ne (by rw [← ax,eq,one_mul])
      have hb : b≠1 := fun eq => zx (by rw [← bx,eq,one_mul])
      have ab : a≠b := fun eq => zy (by rw [← ax,← bx,eq])
      have image : rightSet x (tri a b)=A := by rw [right_tri,ax,bx,sets]
      refine ⟨(x,a,b),Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,ha,hb,ab,?_⟩
        intro good
        exact (Finset.mem_filter.mp inB).2 (image ▸ (right_good x (tri a b) 3 2).mpr good)
      · change (⟨rightSet x (tri a b),(x,a*x)⟩ : (A : Finset X) × (X × X))=⟨A,(x,y)⟩
        rw [image,ax]
  rw [← mark,← bij,Finset.card_product,Finset.card_univ]

/-- Triple subsets with no singleton intersection with any left translate, in an arbitrary finite group. -/
theorem triple_singletons (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    6*((Fintype.card X).choose 3-goodCount X 3 2) =
      Fintype.card X*((involutionPairs X).card+exactCount X 3+3*exactCount X 4) := by
  have size := badTriples_good X
  rw [show (Fintype.card X).choose 3-goodCount X 3 2=(badTriples X).card by omega,
    normalized_triples,badPairs_card]

#print axioms exceptional_triple
#print axioms triple_singletons
end GroupTripleProfile

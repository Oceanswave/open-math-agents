import OMAReductions.R_mo_258842_R1

/-! A universal Borel relation for each countable well-founded hierarchy. -/
namespace CountableRectangleHierarchy
open Set MeasureTheory
private abbrev C := ℕ → Bool
private def row (c:C) (n:ℕ) : C := fun i=>c (Nat.pair n i)
private def pack (cs:ℕ→C) : C := fun i=>cs (Nat.unpair i).1 (Nat.unpair i).2
private theorem unpack (cs:ℕ→C) (n:ℕ) : row (pack cs) n=cs n := by
  funext i;simp [row,pack]
private def sec (U:Set (C×C)) (c:C) : Set C := {x|(c,x)∈U}
private def pull (n:ℕ) (q:C×C) : C×C := (row q.1 n,q.2)
private theorem meas_pull (n:ℕ) : Measurable (pull n) := by
  exact (measurable_pi_iff.mpr fun i=>(measurable_pi_apply (Nat.pair n i)).comp measurable_fst).prodMk measurable_snd
private def alt (U:ℕ→Set (C×C)) : Set (C×C) :=
  ⋃ n, {q | row q.1 0 n=true} ∩ pull 1 ⁻¹' U n
private theorem alt_meas {U:ℕ→Set (C×C)} (h:∀n,MeasurableSet (U n)) : MeasurableSet (alt U) := by
  refine MeasurableSet.iUnion fun n=>MeasurableSet.inter ?_ ((meas_pull 1) (h n))
  have h : Measurable (fun q:C×C=>q.1 (Nat.pair 0 n)) := (measurable_pi_apply _).comp measurable_fst
  exact h (measurableSet_singleton true)
private theorem alt_contains (U:ℕ→Set (C×C)) (n:ℕ) (c:C) :
    ∃k,sec (U n) c=sec (alt U) k := by
  let cs (r:ℕ) : C := if r=0 then fun i=>decide (i=n) else c
  refine ⟨pack cs,?_⟩
  ext x
  simp [sec,alt,pull,unpack,cs]
private def unions (U:Set (C×C)) : Set (C×C) := ⋃ n,pull n ⁻¹' U
private theorem unions_meas {U:Set (C×C)} (h:MeasurableSet U) : MeasurableSet (unions U) :=
  MeasurableSet.iUnion fun n=>(meas_pull n) h
private theorem unions_rep (U:Set (C×C)) (cs:ℕ→C) :
    (⋃n,sec U (cs n))=sec (unions U) (pack cs) := by
  ext x;simp [sec,unions,pull,unpack]
private def base : Set (C×C) := ⋃ n,{q | q.1 n=true ∧ q.2 n=true}
private theorem base_meas : MeasurableSet base := by
  apply MeasurableSet.iUnion;intro n
  have f : Measurable (fun q:C×C=>q.1 n) := (measurable_pi_apply _).comp measurable_fst
  have g : Measurable (fun q:C×C=>q.2 n) := (measurable_pi_apply _).comp measurable_snd
  exact (f (measurableSet_singleton true)).inter (g (measurableSet_singleton true))
private theorem base_empty : sec base (fun _=>false)=∅ := by ext x;simp [base,sec]
private theorem base_coord (i:ℕ) : sec base (fun j=>decide (j=i))={z|z i=true} := by
  ext x;simp [base,sec]

/-- A countable well-founded hierarchy with countable unions and complements has
one Borel set whose sections include all sets at all of its levels. -/
theorem universal (rel:ℕ→ℕ→Prop) (level:ℕ→Set (Set C)) (wf:WellFounded rel)
    (rule:∀ j s,s∈level j → s=∅ ∨ (∃i:ℕ,s={z|z i=true}) ∨
      (∃i t,rel i j ∧ t∈level i ∧ s=tᶜ) ∨
      (∃idx:ℕ→ℕ,∃terms:ℕ→Set C,(∀n,rel (idx n) j ∧ terms n∈level (idx n)) ∧ s=⋃n,terms n)) :
    ∃test:Set (C×C),MeasurableSet test ∧ ∀j s,s∈level j → ∃code:C,s={z|(code,z)∈test} := by
  classical
  have one (j:ℕ) : ∃U:Set (C×C),MeasurableSet U ∧ ∀s∈level j,∃c,s=sec U c := by
    induction j using wf.induction with
    | h j ih =>
      have child (i:ℕ) : ∃U:Set (C×C),MeasurableSet U ∧ (rel i j → ∀s∈level i,∃c,s=sec U c) := by
        by_cases h:rel i j
        · obtain ⟨U,m,c⟩ := ih i h;exact ⟨U,m,fun _=>c⟩
        · exact ⟨∅,MeasurableSet.empty,fun a=>(h a).elim⟩
      choose U meas covered using child
      let V := alt U
      have vm : MeasurableSet V := alt_meas meas
      have incl (i:ℕ) (h:rel i j) (s:Set C) (si:s∈level i) : ∃c,s=sec V c := by
        obtain ⟨a,ea⟩ := covered i h s si
        obtain ⟨b,eb⟩ := alt_contains U i a
        exact ⟨b,ea.trans eb⟩
      let T (i:ℕ) := if i=0 then base else if i=1 then Vᶜ else unions V
      have tm (i:ℕ) : MeasurableSet (T i) := by
        dsimp only [T];split_ifs <;> first | exact base_meas | exact vm.compl | exact unions_meas vm
      refine ⟨alt T,alt_meas tm,?_⟩
      intro s hs
      have push (i:ℕ) (c:C) (eq:s=sec (T i) c) : ∃a,s=sec (alt T) a := by
        obtain ⟨a,e⟩ := alt_contains T i c;exact ⟨a,eq.trans e⟩
      rcases rule j s hs with e|⟨i,e⟩|⟨i,t,h,ht,e⟩|⟨idx,terms,h,e⟩
      · exact push 0 _ (e.trans base_empty.symm)
      · exact push 0 _ (e.trans (base_coord i).symm)
      · obtain ⟨c,hc⟩ := incl i h t ht
        apply push 1 c
        rw [e,hc];rfl
      · choose cs es using fun n=>incl (idx n) (h n).1 (terms n) (h n).2
        apply push 2 (pack cs)
        have tt : T 2=unions V := by simp [T]
        rw [tt,e];simp_rw [es];exact unions_rep V cs
  choose U m rep using one
  refine ⟨alt U,alt_meas m,?_⟩
  intro j s hs
  obtain ⟨c,e⟩ := rep j s hs
  obtain ⟨a,ha⟩ := alt_contains U j c
  exact ⟨a,e.trans ha⟩
end CountableRectangleHierarchy

theorem OMA.solution : OMA.R_mo_258842_R1.H2 := CountableRectangleHierarchy.universal

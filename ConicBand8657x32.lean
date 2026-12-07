import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve138577a0 : Chart := ⟨138577,27052623,43924148,2830871123332,463622806107,9781781120234811,-1047591698943,-171568178825,-3037,10993467141897267852,-23383,84642819288437212441,184569,21,6⟩
private def box138577a0 := curve138577a0.asBox
private theorem pass138577a0 : window curve138577a0 box138577a0 qs29 0 7=true := by decide +kernel
private theorem no138577a0 {u v:ℤ} : ¬ Parameters curve138577a0 u v := by
  apply misses (b:=box138577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138577a0
private def shape138577o0 : Shape 138577:=primeShape curve138577a0 (by
  constructor
  · change Nat.Prime 138577;norm_num
  · decide +kernel) no138577a0
theorem viaConic138577 : PowerfulEuclid.Cube.Primitive.SquareGoal 138577:=squareGoal (by decide +kernel) (clearNorm 138577 138577 (by norm_num) (by decide) (by decide) [shape138577o0] (by decide +kernel))
private def curve138641a0 : Chart := ⟨138641,49669945,14062736,17061457552117,90801279920,120060852549299545,5940337052596,31614544413,-29199,-1220574685288787280110,26020,1087686335532526628599,184505,8,8⟩
private def box138641a0 := curve138641a0.asBox
private theorem pass138641a0 : window curve138641a0 box138641a0 qs29 0 9=true := by decide +kernel
private theorem no138641a0 {u v:ℤ} : ¬ Parameters curve138641a0 u v := by
  apply misses (b:=box138641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138641a0
private def shape138641o0 : Shape 138641:=primeShape curve138641a0 (by
  constructor
  · change Nat.Prime 138641;norm_num
  · decide +kernel) no138641a0
theorem viaConic138641 : PowerfulEuclid.Cube.Primitive.SquareGoal 138641:=squareGoal (by decide +kernel) (clearNorm 138641 138641 (by norm_num) (by decide) (by decide) [shape138641o0] (by decide +kernel))
private def shape138737o0 : Shape 138737:=badShape 138737 17 26578708 44316767 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape138737o1 : Shape 138737:=badShape 138737 17 30908513 41413372 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic138737 : PowerfulEuclid.Cube.Primitive.SquareGoal 138737:=squareGoal (by decide +kernel) (clearNorm 138737 17 (by norm_num) (by decide) (by decide) [shape138737o0,shape138737o1] (by decide +kernel))
private def curve138977a0 : Chart := ⟨138977,33378257,39625472,290074967575370159,14243838064,1675876666196329665049,33190437738608786,1629782895,1853580,355431665684988252320652833,4459997,855222953775963568006427925,184170,9,9⟩
private def box138977a0 := curve138977a0.asBox
private theorem pass138977a0 : window curve138977a0 box138977a0 qs29 0 10=true := by decide +kernel
private theorem no138977a0 {u v:ℤ} : ¬ Parameters curve138977a0 u v := by
  apply misses (b:=box138977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138977a0
private def shape138977o0 : Shape 138977:=primeShape curve138977a0 (by
  constructor
  · change Nat.Prime 138977;norm_num
  · decide +kernel) no138977a0
theorem viaConic138977 : PowerfulEuclid.Cube.Primitive.SquareGoal 138977:=squareGoal (by decide +kernel) (clearNorm 138977 138977 (by norm_num) (by decide) (by decide) [shape138977o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,19,5,3,0,7,3,5,0,3,101,331,3,11,0,3,151,5,3,7,19,3,5,29,3,53,7,3,79,0,3,13]
private def accepted : List ℕ:=[138577,138641,138737,138977]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8657+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8657 {b : ℕ} (lo : 138513≤b) (hi : b<139025) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8657,by omega⟩
  have eq : 16*(8657+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic138577
  · exact viaConic138641
  · exact viaConic138737
  · exact viaConic138977
#print axioms conicRange8657
end PrimeQuartic191889.AllSmall

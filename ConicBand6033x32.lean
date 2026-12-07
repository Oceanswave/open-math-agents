import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape96641o0 : Shape 96641:=badShape 96641 241 17746495 24241264 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape96641o1 : Shape 96641:=badShape 96641 241 17920136 24113185 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic96641 : PowerfulEuclid.Cube.Primitive.SquareGoal 96641:=squareGoal (by decide +kernel) (clearNorm 96641 241 (by norm_num) (by decide) (by decide) [shape96641o0,shape96641o1] (by decide +kernel))
private def curve96737a0 : Chart := ⟨96737,30065303,1160588,10670522434362562246069869,2331901640107640792365009,56586145822150363635776914088,-513622188047091325659070,-112245340382364959293041,18542517823,-50505295090584658613795879815672087661,32802942973,-89347214359206358452317259323464490824,241676,11,10⟩
private def box96737a0 := curve96737a0.asBox
private theorem pass96737a0 : window curve96737a0 box96737a0 qs29 0 11=true := by decide +kernel
private theorem no96737a0 {u v:ℤ} : ¬ Parameters curve96737a0 u v := by
  apply misses (b:=box96737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96737a0
private def shape96737o0 : Shape 96737:=primeShape curve96737a0 (by
  constructor
  · change Nat.Prime 96737;norm_num
  · decide +kernel) no96737a0
theorem viaConic96737 : PowerfulEuclid.Cube.Primitive.SquareGoal 96737:=squareGoal (by decide +kernel) (clearNorm 96737 96737 (by norm_num) (by decide) (by decide) [shape96737o0] (by decide +kernel))
private def curve96769a0 : Chart := ⟨96769,27924840,11241503,131956946947313942,8417575879656705,677711789104579645290,56691092471739821,3616342933214693,-1526998,-444596537437305970844985941,7236957,2107092493757472836800321232,241616,19,6⟩
private def box96769a0 := curve96769a0.asBox
private theorem pass96769a0 : window curve96769a0 box96769a0 qs29 0 7=true := by decide +kernel
private theorem no96769a0 {u v:ℤ} : ¬ Parameters curve96769a0 u v := by
  apply misses (b:=box96769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96769a0
private def shape96769o0 : Shape 96769:=primeShape curve96769a0 (by
  constructor
  · change Nat.Prime 96769;norm_num
  · decide +kernel) no96769a0
theorem viaConic96769 : PowerfulEuclid.Cube.Primitive.SquareGoal 96769:=squareGoal (by decide +kernel) (clearNorm 96769 96769 (by norm_num) (by decide) (by decide) [shape96769o0] (by decide +kernel))
private def ws : Array ℕ:=#[83,5,3,13,7,3,5,0,3,277,31,3,311,0,3,0,5,3,7,11,3,5,19,3,199,7,3,47,37,3,11,5]
private def accepted : List ℕ:=[96641,96737,96769]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6033+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6033 {b : ℕ} (lo : 96529≤b) (hi : b<97041) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6033,by omega⟩
  have eq : 16*(6033+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact viaConic96641
  · exact viaConic96737
  · exact viaConic96769
#print axioms conicRange6033
end PrimeQuartic191889.AllSmall

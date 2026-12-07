import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve113969a0 : Chart := ⟨113969,37868353,6806140,67969044364675067,11969297179248807,398050931682184350020,-24408579146413143,-4298332281371200,131634,-18816465944499285023269927,-3944209,563806268338632727732549763,213716,12,7⟩
private def box113969a0 := curve113969a0.asBox
private theorem pass113969a0 : window curve113969a0 box113969a0 qs29 0 8=true := by decide +kernel
private theorem no113969a0 {u v:ℤ} : ¬ Parameters curve113969a0 u v := by
  apply misses (b:=box113969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113969a0
private def shape113969o0 : Shape 113969:=primeShape curve113969a0 (by
  constructor
  · change Nat.Prime 113969;norm_num
  · decide +kernel) no113969a0
theorem viaConic113969 : PowerfulEuclid.Cube.Primitive.SquareGoal 113969:=squareGoal (by decide +kernel) (clearNorm 113969 113969 (by norm_num) (by decide) (by decide) [shape113969o0] (by decide +kernel))
private def curve114001a0 : Chart := ⟨114001,29060785,25239924,259030069149361103,12616795035,1396380687858302461120,58482035252852756,2848533587,2557176,806188781339480548703134213,6122461,1930199318462435678926104342,213671,11,9⟩
private def box114001a0 := curve114001a0.asBox
private theorem pass114001a0 : window curve114001a0 box114001a0 qs29 0 10=true := by decide +kernel
private theorem no114001a0 {u v:ℤ} : ¬ Parameters curve114001a0 u v := by
  apply misses (b:=box114001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114001a0
private def shape114001o0 : Shape 114001:=primeShape curve114001a0 (by
  constructor
  · change Nat.Prime 114001;norm_num
  · decide +kernel) no114001a0
theorem viaConic114001 : PowerfulEuclid.Cube.Primitive.SquareGoal 114001:=squareGoal (by decide +kernel) (clearNorm 114001 114001 (by norm_num) (by decide) (by decide) [shape114001o0] (by decide +kernel))
private def shape114017o0 : Shape 114017:=badShape 114017 113 18129868 33963433 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape114017o1 : Shape 114017:=badShape 114017 113 24239972 29910377 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic114017 : PowerfulEuclid.Cube.Primitive.SquareGoal 114017:=squareGoal (by decide +kernel) (clearNorm 114017 113 (by norm_num) (by decide) (by decide) [shape114017o0,shape114017o1] (by decide +kernel))
private def curve114113a0 : Chart := ⟨114113,34463356,17269369,16214795243950573,597667949593750,93349148890433645068,-7883898637432903,-290595931835613,922116,-41852893026106878050924467,101213,-4593843791726155329880642,213514,16,6⟩
private def box114113a0 := curve114113a0.asBox
private theorem pass114113a0 : window curve114113a0 box114113a0 qs29 0 7=true := by decide +kernel
private theorem no114113a0 {u v:ℤ} : ¬ Parameters curve114113a0 u v := by
  apply misses (b:=box114113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114113a0
private def shape114113o0 : Shape 114113:=primeShape curve114113a0 (by
  constructor
  · change Nat.Prime 114113;norm_num
  · decide +kernel) no114113a0
theorem viaConic114113 : PowerfulEuclid.Cube.Primitive.SquareGoal 114113:=squareGoal (by decide +kernel) (clearNorm 114113 114113 (by norm_num) (by decide) (by decide) [shape114113o0] (by decide +kernel))
private def curve114161a0 : Chart := ⟨114161,35649695,14728516,580636689772521825837,3967263509834495,3466818921875052774170800,-44851573387391124569,-306453266892542,-81363491,21788831493616171814175128220027,-435003198,116492191570370933613008843337017,213446,32,2⟩
private def box114161a0 := curve114161a0.asBox
private theorem pass114161a0 : window curve114161a0 box114161a0 qs29 0 3=true := by decide +kernel
private theorem no114161a0 {u v:ℤ} : ¬ Parameters curve114161a0 u v := by
  apply misses (b:=box114161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114161a0
private def shape114161o0 : Shape 114161:=primeShape curve114161a0 (by
  constructor
  · change Nat.Prime 114161;norm_num
  · decide +kernel) no114161a0
theorem viaConic114161 : PowerfulEuclid.Cube.Primitive.SquareGoal 114161:=squareGoal (by decide +kernel) (clearNorm 114161 114161 (by norm_num) (by decide) (by decide) [shape114161o0] (by decide +kernel))
private def curve114193a0 : Chart := ⟨114193,20582289,32641244,92728194977,4116151296,389501260183881,-9171871613,-407134111,1645,-63375431643943154,1849,-71234755689757381,213402,20,6⟩
private def box114193a0 := curve114193a0.asBox
private theorem pass114193a0 : window curve114193a0 box114193a0 qs29 0 7=true := by decide +kernel
private theorem no114193a0 {u v:ℤ} : ¬ Parameters curve114193a0 u v := by
  apply misses (b:=box114193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass114193a0
private def shape114193o0 : Shape 114193:=primeShape curve114193a0 (by
  constructor
  · change Nat.Prime 114193;norm_num
  · decide +kernel) no114193a0
theorem viaConic114193 : PowerfulEuclid.Cube.Primitive.SquareGoal 114193:=squareGoal (by decide +kernel) (clearNorm 114193 114193 (by norm_num) (by decide) (by decide) [shape114193o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,7,0,3,0,0,3,13,5,3,71,0,3,5,0,3,0,19,3,23,11,3,7,5,3,43,173,3,5,7,3,11]
private def accepted : List ℕ:=[113969,114001,114017,114113,114161,114193]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7121+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7121 {b : ℕ} (lo : 113937≤b) (hi : b<114449) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7121,by omega⟩
  have eq : 16*(7121+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic113969
  · exact viaConic114001
  · exact viaConic114017
  · exact viaConic114113
  · exact viaConic114161
  · exact viaConic114193
#print axioms conicRange7121
end PrimeQuartic191889.AllSmall

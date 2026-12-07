import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve120097a0 : Chart := ⟨120097,37512072,18028817,1018300011828086239561,27762350577203344356,6152178556620237688420176,-268519973163572822668,-7320775356336620087,-226624511,367651767281788186280542107953769,141425216,-229433393462936703748580418181055,205484,15,5⟩
private def box120097a0 := curve120097a0.asBox
private theorem pass120097a0 : window curve120097a0 box120097a0 qs29 0 6=true := by decide +kernel
private theorem no120097a0 {u v:ℤ} : ¬ Parameters curve120097a0 u v := by
  apply misses (b:=box120097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120097a0
private def shape120097o0 : Shape 120097:=primeShape curve120097a0 (by
  constructor
  · change Nat.Prime 120097;norm_num
  · decide +kernel) no120097a0
theorem viaConic120097 : PowerfulEuclid.Cube.Primitive.SquareGoal 120097:=squareGoal (by decide +kernel) (clearNorm 120097 120097 (by norm_num) (by decide) (by decide) [shape120097o0] (by decide +kernel))
private def curve120193a0 : Chart := ⟨120193,40835519,8295264,31190151411395505,10995845776014127,170582963302020692912,7802262605250902,2750627118788411,217028,9260927904303996908588639,-7749271,-330673645989981654108297506,205361,45,2⟩
private def box120193a0 := curve120193a0.asBox
private theorem pass120193a0 : window curve120193a0 box120193a0 qs29 0 3=true := by decide +kernel
private theorem no120193a0 {u v:ℤ} : ¬ Parameters curve120193a0 u v := by
  apply misses (b:=box120193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120193a0
private def shape120193o0 : Shape 120193:=primeShape curve120193a0 (by
  constructor
  · change Nat.Prime 120193;norm_num
  · decide +kernel) no120193a0
theorem viaConic120193 : PowerfulEuclid.Cube.Primitive.SquareGoal 120193:=squareGoal (by decide +kernel) (clearNorm 120193 120193 (by norm_num) (by decide) (by decide) [shape120193o0] (by decide +kernel))
private def curve120209a0 : Chart := ⟨120209,17595952,37781305,3968640563869793,163446335212248,15088195658454561280,-451624179565932,-18599899853695,-548774,942250231521722927895005,195403,-335508828752891400247584,205340,13,10⟩
private def box120209a0 := curve120209a0.asBox
private theorem pass120209a0 : window curve120209a0 box120209a0 qs29 0 11=true := by decide +kernel
private theorem no120209a0 {u v:ℤ} : ¬ Parameters curve120209a0 u v := by
  apply misses (b:=box120209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120209a0
private def shape120209o0 : Shape 120209:=primeShape curve120209a0 (by
  constructor
  · change Nat.Prime 120209;norm_num
  · decide +kernel) no120209a0
theorem viaConic120209 : PowerfulEuclid.Cube.Primitive.SquareGoal 120209:=squareGoal (by decide +kernel) (clearNorm 120209 120209 (by norm_num) (by decide) (by decide) [shape120209o0] (by decide +kernel))
private def curve120401a0 : Chart := ⟨120401,35951776,21280295,75061120289539753051,348623062484762000,448821105920237544027376,-32006447338609667562,-148654664990369549,81996031,-15692369705779885049687402861733,9148684,-1750871717795135009350810499141,205095,12,7⟩
private def box120401a0 := curve120401a0.asBox
private theorem pass120401a0 : window curve120401a0 box120401a0 qs29 0 8=true := by decide +kernel
private theorem no120401a0 {u v:ℤ} : ¬ Parameters curve120401a0 u v := by
  apply misses (b:=box120401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120401a0
private def shape120401o0 : Shape 120401:=primeShape curve120401a0 (by
  constructor
  · change Nat.Prime 120401;norm_num
  · decide +kernel) no120401a0
theorem viaConic120401 : PowerfulEuclid.Cube.Primitive.SquareGoal 120401:=squareGoal (by decide +kernel) (clearNorm 120401 120401 (by norm_num) (by decide) (by decide) [shape120401o0] (by decide +kernel))
private def curve120577a0 : Chart := ⟨120577,39834468,12894247,2961200428,212759127,18200173710126,309692661,22251091,72,137047506985057,601,1143965995805823,204870,85,1⟩
private def box120577a0 := curve120577a0.asBox
private theorem pass120577a0 : window curve120577a0 box120577a0 qs29 0 2=true := by decide +kernel
private theorem no120577a0 {u v:ℤ} : ¬ Parameters curve120577a0 u v := by
  apply misses (b:=box120577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120577a0
private def shape120577o0 : Shape 120577:=primeShape curve120577a0 (by
  constructor
  · change Nat.Prime 120577;norm_num
  · decide +kernel) no120577a0
theorem viaConic120577 : PowerfulEuclid.Cube.Primitive.SquareGoal 120577:=squareGoal (by decide +kernel) (clearNorm 120577 120577 (by norm_num) (by decide) (by decide) [shape120577o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,7,3,5,107,3,0,0,3,11,53,3,13,5,3,7,61,3,5,0,3,83,7,3,211,13,3,43,5,3,0]
private def accepted : List ℕ:=[120097,120193,120209,120401,120577]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7505+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7505 {b : ℕ} (lo : 120081≤b) (hi : b<120593) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7505,by omega⟩
  have eq : 16*(7505+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic120097
  · exact viaConic120193
  · exact viaConic120209
  · exact viaConic120401
  · exact viaConic120577
#print axioms conicRange7505
end PrimeQuartic191889.AllSmall

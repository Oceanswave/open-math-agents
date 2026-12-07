import WiderConicSearch
import MixedConic16609
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve16193a0 : Chart := ⟨16193,2023999,386584,8636093483017,4979796539625,8216530896703156,3247705959089,1872711883978,-52979,-163701107133511905797,1440,4449491199763248539,923491,66,47⟩
private def box16193a0 := curve16193a0.asBox
private theorem pass16193a0 : window curve16193a0 box16193a0 qs29 0 48=true := by decide +kernel
private theorem no16193a0 {u v:ℤ} : ¬ Parameters curve16193a0 u v := by
  apply misses (b:=box16193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤47 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16193a0
private def shape16193o0 : Shape 16193:=primeShape curve16193a0 (by
  constructor
  · change Nat.Prime 16193;norm_num
  · decide +kernel) no16193a0
theorem viaConic16193 : PowerfulEuclid.Cube.Primitive.SquareGoal 16193:=squareGoal (by decide +kernel) (clearNorm 16193 16193 (by norm_num) (by decide) (by decide) [shape16193o0] (by decide +kernel))
private def curve16273a0 : Chart := ⟨16273,1993519,578916,19077371068,860085351,26552981726231,1986474001,89558314,1975,5460655198708604,-3244,-8969298969423145,920084,49,33⟩
private def box16273a0 := curve16273a0.asBox
private theorem pass16273a0 : window curve16273a0 box16273a0 qs29 0 34=true := by decide +kernel
private theorem no16273a0 {u v:ℤ} : ¬ Parameters curve16273a0 u v := by
  apply misses (b:=box16273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16273a0
private def shape16273o0 : Shape 16273:=primeShape curve16273a0 (by
  constructor
  · change Nat.Prime 16273;norm_num
  · decide +kernel) no16273a0
theorem viaConic16273 : PowerfulEuclid.Cube.Primitive.SquareGoal 16273:=squareGoal (by decide +kernel) (clearNorm 16273 16273 (by norm_num) (by decide) (by decide) [shape16273o0] (by decide +kernel))
private def curve16369a0 : Chart := ⟨16369,2082420,222497,124543346796,1183376411,179532756558906,-50634166931,-481111840,-2536,185104119990235397,-14965,1092304083459728989,916034,64,22⟩
private def box16369a0 := curve16369a0.asBox
private theorem pass16369a0 : window curve16369a0 box16369a0 qs29 0 23=true := by decide +kernel
private theorem no16369a0 {u v:ℤ} : ¬ Parameters curve16369a0 u v := by
  apply misses (b:=box16369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16369a0
private def shape16369o0 : Shape 16369:=primeShape curve16369a0 (by
  constructor
  · change Nat.Prime 16369;norm_num
  · decide +kernel) no16369a0
theorem viaConic16369 : PowerfulEuclid.Cube.Primitive.SquareGoal 16369:=squareGoal (by decide +kernel) (clearNorm 16369 16369 (by norm_num) (by decide) (by decide) [shape16369o0] (by decide +kernel))
private def curve16417a0 : Chart := ⟨16417,2103488,3663,999,64,1445752,359,23,0,1,1,519544,914024,46,30⟩
private def box16417a0 := curve16417a0.asBox
private theorem pass16417a0 : window curve16417a0 box16417a0 qs29 0 31=true := by decide +kernel
private theorem no16417a0 {u v:ℤ} : ¬ Parameters curve16417a0 u v := by
  apply misses (b:=box16417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16417a0
private def shape16417o0 : Shape 16417:=primeShape curve16417a0 (by
  constructor
  · change Nat.Prime 16417;norm_num
  · decide +kernel) no16417a0
theorem viaConic16417 : PowerfulEuclid.Cube.Primitive.SquareGoal 16417:=squareGoal (by decide +kernel) (clearNorm 16417 16417 (by norm_num) (by decide) (by decide) [shape16417o0] (by decide +kernel))
private def curve16433a0 : Chart := ⟨16433,2078336,343721,1375847,285376,1869498592,205300,42583,29,8089877557,14,3905458131,913357,44,41⟩
private def box16433a0 := curve16433a0.asBox
private theorem pass16433a0 : window curve16433a0 box16433a0 qs29 0 42=true := by decide +kernel
private theorem no16433a0 {u v:ℤ} : ¬ Parameters curve16433a0 u v := by
  apply misses (b:=box16433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16433a0
private def shape16433o0 : Shape 16433:=primeShape curve16433a0 (by
  constructor
  · change Nat.Prime 16433;norm_num
  · decide +kernel) no16433a0
theorem viaConic16433 : PowerfulEuclid.Cube.Primitive.SquareGoal 16433:=squareGoal (by decide +kernel) (clearNorm 16433 16433 (by norm_num) (by decide) (by decide) [shape16433o0] (by decide +kernel))
private def curve16481a0 : Chart := ⟨16481,2053865,508196,1917447290845,73156966784,2719868072445095,912815100606,34826920309,-19138,-24780140867395886725,-24453,-31662074648888683148,911361,50,33⟩
private def box16481a0 := curve16481a0.asBox
private theorem pass16481a0 : window curve16481a0 box16481a0 qs29 0 34=true := by decide +kernel
private theorem no16481a0 {u v:ℤ} : ¬ Parameters curve16481a0 u v := by
  apply misses (b:=box16481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16481a0
private def shape16481o0 : Shape 16481:=primeShape curve16481a0 (by
  constructor
  · change Nat.Prime 16481;norm_num
  · decide +kernel) no16481a0
theorem viaConic16481 : PowerfulEuclid.Cube.Primitive.SquareGoal 16481:=squareGoal (by decide +kernel) (clearNorm 16481 16481 (by norm_num) (by decide) (by decide) [shape16481o0] (by decide +kernel))
private def curve16529a0 : Chart := ⟨16529,1895983,959740,304780734380665483,21093916858971543,403653712873846939280,146236281458327203,10121033303221810,10681256,2068706597776555864601360357,-6191275,-1199103498797243124835673571,909375,57,33⟩
private def box16529a0 := curve16529a0.asBox
private theorem pass16529a0 : window curve16529a0 box16529a0 qs29 0 34=true := by decide +kernel
private theorem no16529a0 {u v:ℤ} : ¬ Parameters curve16529a0 u v := by
  apply misses (b:=box16529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16529a0
private def shape16529o0 : Shape 16529:=primeShape curve16529a0 (by
  constructor
  · change Nat.Prime 16529;norm_num
  · decide +kernel) no16529a0
theorem viaConic16529 : PowerfulEuclid.Cube.Primitive.SquareGoal 16529:=squareGoal (by decide +kernel) (clearNorm 16529 16529 (by norm_num) (by decide) (by decide) [shape16529o0] (by decide +kernel))
private def curve16561a0 : Chart := ⟨16561,1898559,968300,23031700,1898559,30258600489,-10940039,-901814,-3,43118432782,-452,6496510539155,908057,166,11⟩
private def box16561a0 := curve16561a0.asBox
private theorem pass16561a0 : window curve16561a0 box16561a0 qs29 0 12=true := by decide +kernel
private theorem no16561a0 {u v:ℤ} : ¬ Parameters curve16561a0 u v := by
  apply misses (b:=box16561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16561a0
private def shape16561o0 : Shape 16561:=primeShape curve16561a0 (by
  constructor
  · change Nat.Prime 16561;norm_num
  · decide +kernel) no16561a0
theorem viaConic16561 : PowerfulEuclid.Cube.Primitive.SquareGoal 16561:=squareGoal (by decide +kernel) (clearNorm 16561 16561 (by norm_num) (by decide) (by decide) [shape16561o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,7,0,3,5,109,3,0,7,3,19,31,3,0,5,3,0,0,3,5,0,3,7,0,3,0,11,3,0,5,3]
private def accepted : List ℕ:=[16193,16273,16369,16417,16433,16481,16529,16561,16609]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1009+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1009 {b : ℕ} (lo : 16145≤b) (hi : b<16657) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1009,by omega⟩
  have eq : 16*(1009+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic16193
  · exact viaConic16273
  · exact viaConic16369
  · exact viaConic16417
  · exact viaConic16433
  · exact viaConic16481
  · exact viaConic16529
  · exact viaConic16561
  · exact viaConic16609
#print axioms conicRange1009
end PrimeQuartic191889.AllSmall

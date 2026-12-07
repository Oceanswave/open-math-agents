import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve60689a0 : Chart := ⟨60689,12517360,8175737,2242902392735,262502822736,7244321897087980,597619880179,69943705967,-18774,-36238416742637837579,-7619,-14706535483229875600,342843,20,15⟩
private def box60689a0 := curve60689a0.asBox
private theorem pass60689a0 : window curve60689a0 box60689a0 qs29 0 16=true := by decide +kernel
private theorem no60689a0 {u v:ℤ} : ¬ Parameters curve60689a0 u v := by
  apply misses (b:=box60689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60689a0
private def shape60689o0 : Shape 60689:=primeShape curve60689a0 (by
  constructor
  · change Nat.Prime 60689;norm_num
  · decide +kernel) no60689a0
theorem viaConic60689 : PowerfulEuclid.Cube.Primitive.SquareGoal 60689:=squareGoal (by decide +kernel) (clearNorm 60689 60689 (by norm_num) (by decide) (by decide) [shape60689o0] (by decide +kernel))
private def shape60721o0 : Shape 60721:=badShape 60721 41 2516140 14749569 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape60721o1 : Shape 60721:=badShape 60721 41 10065780 11070719 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic60721 : PowerfulEuclid.Cube.Primitive.SquareGoal 60721:=squareGoal (by decide +kernel) (clearNorm 60721 41 (by norm_num) (by decide) (by decide) [shape60721o0,shape60721o1] (by decide +kernel))
private def curve60737a0 : Chart := ⟨60737,11505337,9575228,73801184449,53001216,250180332458069,-34854033469,-25030847,247,-29183664940239552,5272,-622899925364141369,342640,21,13⟩
private def box60737a0 := curve60737a0.asBox
private theorem pass60737a0 : window curve60737a0 box60737a0 qs29 0 14=true := by decide +kernel
private theorem no60737a0 {u v:ℤ} : ¬ Parameters curve60737a0 u v := by
  apply misses (b:=box60737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60737a0
private def shape60737o0 : Shape 60737:=primeShape curve60737a0 (by
  constructor
  · change Nat.Prime 60737;norm_num
  · decide +kernel) no60737a0
theorem viaConic60737 : PowerfulEuclid.Cube.Primitive.SquareGoal 60737:=squareGoal (by decide +kernel) (clearNorm 60737 60737 (by norm_num) (by decide) (by decide) [shape60737o0] (by decide +kernel))
private def curve60913a0 : Chart := ⟨60913,11077316,10163871,11920290903,755768000,37209588392162,1091555095,69206567,1173,3996793267217816,-1000,-3407325888506237,341897,21,14⟩
private def box60913a0 := curve60913a0.asBox
private theorem pass60913a0 : window curve60913a0 box60913a0 qs29 0 15=true := by decide +kernel
private theorem no60913a0 {u v:ℤ} : ¬ Parameters curve60913a0 u v := by
  apply misses (b:=box60913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60913a0
private def shape60913o0 : Shape 60913:=primeShape curve60913a0 (by
  constructor
  · change Nat.Prime 60913;norm_num
  · decide +kernel) no60913a0
theorem viaConic60913 : PowerfulEuclid.Cube.Primitive.SquareGoal 60913:=squareGoal (by decide +kernel) (clearNorm 60913 60913 (by norm_num) (by decide) (by decide) [shape60913o0] (by decide +kernel))
private def curve60961a0 : Chart := ⟨60961,11599991,9590940,130377060,11599991,408176021773,-5763491,-512793,13,-234571517127,261,-4709474305396,341695,27,11⟩
private def box60961a0 := curve60961a0.asBox
private theorem pass60961a0 : window curve60961a0 box60961a0 qs29 0 12=true := by decide +kernel
private theorem no60961a0 {u v:ℤ} : ¬ Parameters curve60961a0 u v := by
  apply misses (b:=box60961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60961a0
private def shape60961o0 : Shape 60961:=primeShape curve60961a0 (by
  constructor
  · change Nat.Prime 60961;norm_num
  · decide +kernel) no60961a0
theorem viaConic60961 : PowerfulEuclid.Cube.Primitive.SquareGoal 60961:=squareGoal (by decide +kernel) (clearNorm 60961 60961 (by norm_num) (by decide) (by decide) [shape60961o0] (by decide +kernel))
private def curve61057a0 : Chart := ⟨61057,6906393,13413412,36311054511368279,5650649377274421,58147682831505744672,12575874288768641,1957030914545978,1920791,38682261006353282355626530,733672,14775210731960544053162071,341292,25,22⟩
private def box61057a0 := curve61057a0.asBox
private theorem pass61057a0 : window curve61057a0 box61057a0 qs29 0 23=true := by decide +kernel
private theorem no61057a0 {u v:ℤ} : ¬ Parameters curve61057a0 u v := by
  apply misses (b:=box61057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61057a0
private def shape61057o0 : Shape 61057:=primeShape curve61057a0 (by
  constructor
  · change Nat.Prime 61057;norm_num
  · decide +kernel) no61057a0
theorem viaConic61057 : PowerfulEuclid.Cube.Primitive.SquareGoal 61057:=squareGoal (by decide +kernel) (clearNorm 61057 61057 (by norm_num) (by decide) (by decide) [shape61057o0] (by decide +kernel))
private def curve61121a0 : Chart := ⟨61121,12427756,8595655,12226848529,511508250,41798675508964,3748641553,156823819,212,2716800598154557,5305,67984090439669457,341024,58,4⟩
private def box61121a0 := curve61121a0.asBox
private theorem pass61121a0 : window curve61121a0 box61121a0 qs29 0 5=true := by decide +kernel
private theorem no61121a0 {u v:ℤ} : ¬ Parameters curve61121a0 u v := by
  apply misses (b:=box61121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61121a0
private def shape61121o0 : Shape 61121:=primeShape curve61121a0 (by
  constructor
  · change Nat.Prime 61121;norm_num
  · decide +kernel) no61121a0
theorem viaConic61121 : PowerfulEuclid.Cube.Primitive.SquareGoal 61121:=squareGoal (by decide +kernel) (clearNorm 61121 61121 (by norm_num) (by decide) (by decide) [shape61121o0] (by decide +kernel))
private def curve61153a0 : Chart := ⟨61153,14962519,2194596,7258902097520441123,1835742257287981471,26067009081951991023156,2657602662230428377,672095234870840216,-8217611,-78425246688888735862331726495,68741123,656034890060656719480522536026,340890,28,9⟩
private def box61153a0 := curve61153a0.asBox
private theorem pass61153a0 : window curve61153a0 box61153a0 qs29 0 10=true := by decide +kernel
private theorem no61153a0 {u v:ℤ} : ¬ Parameters curve61153a0 u v := by
  apply misses (b:=box61153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61153a0
private def shape61153o0 : Shape 61153:=primeShape curve61153a0 (by
  constructor
  · change Nat.Prime 61153;norm_num
  · decide +kernel) no61153a0
theorem viaConic61153 : PowerfulEuclid.Cube.Primitive.SquareGoal 61153:=squareGoal (by decide +kernel) (clearNorm 61153 61153 (by norm_num) (by decide) (by decide) [shape61153o0] (by decide +kernel))
private def curve61169a0 : Chart := ⟨61169,14964703,2220460,1942765606316,13799684639,7507325847080345,708548624037,5032901309,10441,28587528774406173656,21982,60186865005171584073,340823,26,7⟩
private def box61169a0 := curve61169a0.asBox
private theorem pass61169a0 : window curve61169a0 box61169a0 qs29 0 8=true := by decide +kernel
private theorem no61169a0 {u v:ℤ} : ¬ Parameters curve61169a0 u v := by
  apply misses (b:=box61169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61169a0
private def shape61169o0 : Shape 61169:=primeShape curve61169a0 (by
  constructor
  · change Nat.Prime 61169;norm_num
  · decide +kernel) no61169a0
theorem viaConic61169 : PowerfulEuclid.Cube.Primitive.SquareGoal 61169:=squareGoal (by decide +kernel) (clearNorm 61169 61169 (by norm_num) (by decide) (by decide) [shape61169o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,0,0,3,67,5,3,61,127,3,5,23,3,0,11,3,0,7,3,13,5,3,0,157,3,5,0,3,0,0,3]
private def accepted : List ℕ:=[60689,60721,60737,60913,60961,61057,61121,61153,61169]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3793+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3793 {b : ℕ} (lo : 60689≤b) (hi : b<61201) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3793,by omega⟩
  have eq : 16*(3793+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic60689
  · exact viaConic60721
  · exact viaConic60737
  · exact viaConic60913
  · exact viaConic60961
  · exact viaConic61057
  · exact viaConic61121
  · exact viaConic61153
  · exact viaConic61169
#print axioms conicRange3793
end PrimeQuartic191889.AllSmall

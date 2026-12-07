import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve21313a0 : Chart := ⟨21313,3110616,73279,1612786313828735,563747975700876,2639908793159236152,-621311311338401,-217178798606965,475193,-483271726770561493330725,-695622,707448226551299213401093,751527,47,26⟩
private def box21313a0 := curve21313a0.asBox
private theorem pass21313a0 : window curve21313a0 box21313a0 qs29 0 27=true := by decide +kernel
private theorem no21313a0 {u v:ℤ} : ¬ Parameters curve21313a0 u v := by
  apply misses (b:=box21313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21313a0
private def shape21313o0 : Shape 21313:=primeShape curve21313a0 (by
  constructor
  · change Nat.Prime 21313;norm_num
  · decide +kernel) no21313a0
theorem viaConic21313 : PowerfulEuclid.Cube.Primitive.SquareGoal 21313:=squareGoal (by decide +kernel) (clearNorm 21313 21313 (by norm_num) (by decide) (by decide) [shape21313o0] (by decide +kernel))
private def shape21361o0 : Shape 21361:=badShape 21361 41 1190295 2886184 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve21361a0 : Chart := ⟨21361,2715984,1539575,81133799581984651370052498526682359,6928918582949356013684166108696534,126558649251412232884766324290724377050,19340216958844696893277370849002393,1651676482240908491647643885344657,5027831678174499,151681315901644861354509574049049345364248902859927437,4225342629575393,127471556570090155701245606465929905410451326018612260,750260,40,33⟩
private def box21361a0 := curve21361a0.asBox
private theorem pass21361a0 : window curve21361a0 box21361a0 qs29 0 34=true := by decide +kernel
private theorem no21361a0 {u v:ℤ} : ¬ Parameters curve21361a0 u v := by
  apply misses (b:=box21361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21361a0
private def curve21361a1 : Chart := ⟨21361,2715984,1539575,450628219508874787434423357275395715380672809509797264,38484161474503632875656078775430116795323277534125095,702924047307643483105077687104677036797915515788485261708,-5477640560087009710317013641444424230676260163107079,-467796721748641852600830350356452050471180179317161,1589317046338835707158140,-13579822338682182884747199720506240697317274175587782075149384692217795118043857,68347056343287993255184467,-583987244490849277832385650400422675266525879944577125652650386519049124371043823,750260,276,4⟩
private def box21361a1 := curve21361a1.asBox
private theorem pass21361a1 : window curve21361a1 box21361a1 qs29 0 5=true := by decide +kernel
private theorem no21361a1 {u v:ℤ} : ¬ Parameters curve21361a1 u v := by
  apply misses (b:=box21361a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21361a1
private def shape21361o1 : Shape 21361:=doubleShape curve21361a0 curve21361a1 41 521 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no21361a0 no21361a1
theorem viaConic21361 : PowerfulEuclid.Cube.Primitive.SquareGoal 21361:=squareGoal (by decide +kernel) (clearNorm 21361 41 (by norm_num) (by decide) (by decide) [shape21361o0,shape21361o1] (by decide +kernel))
private def curve21377a0 : Chart := ⟨21377,2887783,1195612,1975670881162827113,183039162717357,3357223199244673400224,-195825136163234270,-18142530369853,-15048889,5007702182281070061822259304,32839787,-10927841452318873171456034223,749839,40,28⟩
private def box21377a0 := curve21377a0.asBox
private theorem pass21377a0 : window curve21377a0 box21377a0 qs29 0 29=true := by decide +kernel
private theorem no21377a0 {u v:ℤ} : ¬ Parameters curve21377a0 u v := by
  apply misses (b:=box21377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21377a0
private def shape21377o0 : Shape 21377:=primeShape curve21377a0 (by
  constructor
  · change Nat.Prime 21377;norm_num
  · decide +kernel) no21377a0
theorem viaConic21377 : PowerfulEuclid.Cube.Primitive.SquareGoal 21377:=squareGoal (by decide +kernel) (clearNorm 21377 21377 (by norm_num) (by decide) (by decide) [shape21377o0] (by decide +kernel))
private def curve21521a0 : Chart := ⟨21521,1281256,2885465,768778007882,1483213977,866408823052310,131850773747,254381510,7903,1174347370762724804,16677,2478121106188784203,746073,77,22⟩
private def box21521a0 := curve21521a0.asBox
private theorem pass21521a0 : window curve21521a0 box21521a0 qs29 0 23=true := by decide +kernel
private theorem no21521a0 {u v:ℤ} : ¬ Parameters curve21521a0 u v := by
  apply misses (b:=box21521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21521a0
private def shape21521o0 : Shape 21521:=primeShape curve21521a0 (by
  constructor
  · change Nat.Prime 21521;norm_num
  · decide +kernel) no21521a0
theorem viaConic21521 : PowerfulEuclid.Cube.Primitive.SquareGoal 21521:=squareGoal (by decide +kernel) (clearNorm 21521 21521 (by norm_num) (by decide) (by decide) [shape21521o0] (by decide +kernel))
private def curve21569a0 : Chart := ⟨21569,2717665,1627472,109738898254709213,42846676719365808,111508099468742097907,11410618624359916,4455184944823733,-2080921,-24127404280759025124659325,8656445,100367841042093889794582106,744827,105,21⟩
private def box21569a0 := curve21569a0.asBox
private theorem pass21569a0 : window curve21569a0 box21569a0 qs29 0 22=true := by decide +kernel
private theorem no21569a0 {u v:ℤ} : ¬ Parameters curve21569a0 u v := by
  apply misses (b:=box21569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21569a0
private def shape21569o0 : Shape 21569:=primeShape curve21569a0 (by
  constructor
  · change Nat.Prime 21569;norm_num
  · decide +kernel) no21569a0
theorem viaConic21569 : PowerfulEuclid.Cube.Primitive.SquareGoal 21569:=squareGoal (by decide +kernel) (clearNorm 21569 21569 (by norm_num) (by decide) (by decide) [shape21569o0] (by decide +kernel))
private def curve21601a0 : Chart := ⟨21601,1499976,2798065,59503071192097,8640601103250,48183429662894322,-3907847165949,-567469003817,-2969,9395201425924293562,-208665,660306401327212097041,744000,82,28⟩
private def box21601a0 := curve21601a0.asBox
private theorem pass21601a0 : window curve21601a0 box21601a0 qs29 0 29=true := by decide +kernel
private theorem no21601a0 {u v:ℤ} : ¬ Parameters curve21601a0 u v := by
  apply misses (b:=box21601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21601a0
private def shape21601o0 : Shape 21601:=primeShape curve21601a0 (by
  constructor
  · change Nat.Prime 21601;norm_num
  · decide +kernel) no21601a0
theorem viaConic21601 : PowerfulEuclid.Cube.Primitive.SquareGoal 21601:=squareGoal (by decide +kernel) (clearNorm 21601 21601 (by norm_num) (by decide) (by decide) [shape21601o0] (by decide +kernel))
private def curve21617a0 : Chart := ⟨21617,3151073,415028,101785718074491,17997718924081,173507597234128472,18538991206019,3278058642940,53626,1694701262898151674721,-319401,-10093784322361029035497,743587,51,21⟩
private def box21617a0 := curve21617a0.asBox
private theorem pass21617a0 : window curve21617a0 box21617a0 qs29 0 22=true := by decide +kernel
private theorem no21617a0 {u v:ℤ} : ¬ Parameters curve21617a0 u v := by
  apply misses (b:=box21617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21617a0
private def shape21617o0 : Shape 21617:=primeShape curve21617a0 (by
  constructor
  · change Nat.Prime 21617;norm_num
  · decide +kernel) no21617a0
theorem viaConic21617 : PowerfulEuclid.Cube.Primitive.SquareGoal 21617:=squareGoal (by decide +kernel) (clearNorm 21617 21617 (by norm_num) (by decide) (by decide) [shape21617o0] (by decide +kernel))
private def curve21649a0 : Chart := ⟨21649,3123055,626868,3634744303708,7955480637,6420542988079987,364946458703,798769939,1821,1173915922012142056,47894,30875084661641697765,742762,33,29⟩
private def box21649a0 := curve21649a0.asBox
private theorem pass21649a0 : window curve21649a0 box21649a0 qs29 0 30=true := by decide +kernel
private theorem no21649a0 {u v:ℤ} : ¬ Parameters curve21649a0 u v := by
  apply misses (b:=box21649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21649a0
private def shape21649o0 : Shape 21649:=primeShape curve21649a0 (by
  constructor
  · change Nat.Prime 21649;norm_num
  · decide +kernel) no21649a0
theorem viaConic21649 : PowerfulEuclid.Cube.Primitive.SquareGoal 21649:=squareGoal (by decide +kernel) (clearNorm 21649 21649 (by norm_num) (by decide) (by decide) [shape21649o0] (by decide +kernel))
private def curve21713a0 : Chart := ⟨21713,3199079,50816,265678156647720514760,128963838698467982521,411240052178568042195779,79607793115345983359,38642719898427806529,-288972107,-35608285664858927728428769653970,-84511418,-10413831097152573110764058053023,741119,46,30⟩
private def box21713a0 := curve21713a0.asBox
private theorem pass21713a0 : window curve21713a0 box21713a0 qs29 0 31=true := by decide +kernel
private theorem no21713a0 {u v:ℤ} : ¬ Parameters curve21713a0 u v := by
  apply misses (b:=box21713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21713a0
private def shape21713o0 : Shape 21713:=primeShape curve21713a0 (by
  constructor
  · change Nat.Prime 21713;norm_num
  · decide +kernel) no21713a0
theorem viaConic21713 : PowerfulEuclid.Cube.Primitive.SquareGoal 21713:=squareGoal (by decide +kernel) (clearNorm 21713 21713 (by norm_num) (by decide) (by decide) [shape21713o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,13,3,0,7,3,0,0,3,79,5,3,43,109,3,5,0,3,7,0,3,0,0,3,0,5,3,13,0,3,5,47]
private def accepted : List ℕ:=[21313,21361,21377,21521,21569,21601,21617,21649,21713]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1329+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1329 {b : ℕ} (lo : 21265≤b) (hi : b<21777) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1329,by omega⟩
  have eq : 16*(1329+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic21313
  · exact viaConic21361
  · exact viaConic21377
  · exact viaConic21521
  · exact viaConic21569
  · exact viaConic21601
  · exact viaConic21617
  · exact viaConic21649
  · exact viaConic21713
#print axioms conicRange1329
end PrimeQuartic191889.AllSmall

import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve100129a0 : Chart := ⟨100129,31677920,619983,12766539390631420147,8568824343010812592,51975208833358259597904,5759108717168390840,3865479082446753723,1763444,41346619091253290725592434047,-97631841,-2289126584685879319585887134312,235509,33,5⟩
private def box100129a0 := curve100129a0.asBox
private theorem pass100129a0 : window curve100129a0 box100129a0 qs29 0 6=true := by decide +kernel
private theorem no100129a0 {u v:ℤ} : ¬ Parameters curve100129a0 u v := by
  apply misses (b:=box100129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100129a0
private def shape100129o0 : Shape 100129:=primeShape curve100129a0 (by
  constructor
  · change Nat.Prime 100129;norm_num
  · decide +kernel) no100129a0
theorem viaConic100129 : PowerfulEuclid.Cube.Primitive.SquareGoal 100129:=squareGoal (by decide +kernel) (clearNorm 100129 100129 (by norm_num) (by decide) (by decide) [shape100129o0] (by decide +kernel))
private def curve100193a0 : Chart := ⟨100193,24294116,20386199,20205729951165287,157512941791744,98935474674038178022,-732158665759803,-5707512947113,1208030,-4330723175401273464841997,-1760507,6311323779505616370262816,235396,13,10⟩
private def box100193a0 := curve100193a0.asBox
private theorem pass100193a0 : window curve100193a0 box100193a0 qs29 0 11=true := by decide +kernel
private theorem no100193a0 {u v:ℤ} : ¬ Parameters curve100193a0 u v := by
  apply misses (b:=box100193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100193a0
private def shape100193o0 : Shape 100193:=primeShape curve100193a0 (by
  constructor
  · change Nat.Prime 100193;norm_num
  · decide +kernel) no100193a0
theorem viaConic100193 : PowerfulEuclid.Cube.Primitive.SquareGoal 100193:=squareGoal (by decide +kernel) (clearNorm 100193 100193 (by norm_num) (by decide) (by decide) [shape100193o0] (by decide +kernel))
private def curve100417a0 : Chart := ⟨100417,28927052,13258503,357259473,28927052,1842237902582,-73688552,-5966511,-14,5319735241089,373,-141732946066157,235002,17,7⟩
private def box100417a0 := curve100417a0.asBox
private theorem pass100417a0 : window curve100417a0 box100417a0 qs29 0 8=true := by decide +kernel
private theorem no100417a0 {u v:ℤ} : ¬ Parameters curve100417a0 u v := by
  apply misses (b:=box100417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100417a0
private def shape100417o0 : Shape 100417:=primeShape curve100417a0 (by
  constructor
  · change Nat.Prime 100417;norm_num
  · decide +kernel) no100417a0
theorem viaConic100417 : PowerfulEuclid.Cube.Primitive.SquareGoal 100417:=squareGoal (by decide +kernel) (clearNorm 100417 100417 (by norm_num) (by decide) (by decide) [shape100417o0] (by decide +kernel))
private def curve100481a0 : Chart := ⟨100481,7473575,30961996,15498839628871017838314851712010771802701982654964,1249650902960930780336634066376051997063936503225,24170936021131912621943179890656740084327018312424005,-5662658888980505858489554002376896717737218270573,-456572683066705984500918932730335141211419507141,-10699965414408561060581,94492439074721762969323160465876283581147296291409428151271690398773742193,13369699265387241640698,-118069119324512033135645410037583796559762728424378704812366892284781502015,234890,47,7⟩
private def box100481a0 := curve100481a0.asBox
private theorem pass100481a0 : window curve100481a0 box100481a0 qs29 0 8=true := by decide +kernel
private theorem no100481a0 {u v:ℤ} : ¬ Parameters curve100481a0 u v := by
  apply misses (b:=box100481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100481a0
private def curve100481a1 : Chart := ⟨100481,7473575,30961996,102587299846795010784573651675925700488629203050383701810678995516317097,8271478056141998402934224456581713319231086362923704245565091340721925,159988174634605999781695480650688946359918402360691067923262358961939546540,-36032771033346979769420406896786738186984407871464779196899763326052927,-2905274584177779751231153433630308717673110195420482455788630111171242,-1591270039965429375428680410800465,89420240252113426765467472303167189572521795900355931701190961249442850410248090882496814294152323365879077,-366150335971698474396889557657467,20575546694571485931755190743096966784924598390194126569362894231395460086589918169500076137251167043081544,234890,25,13⟩
private def box100481a1 := curve100481a1.asBox
private theorem pass100481a1 : window curve100481a1 box100481a1 qs29 0 14=true := by decide +kernel
private theorem no100481a1 {u v:ℤ} : ¬ Parameters curve100481a1 u v := by
  apply misses (b:=box100481a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100481a1
private def shape100481o0 : Shape 100481:=doubleShape curve100481a0 curve100481a1 89 1129 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no100481a0 no100481a1
private def shape100481o1 : Shape 100481:=badShape 100481 89 13763815 28723804 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic100481 : PowerfulEuclid.Cube.Primitive.SquareGoal 100481:=squareGoal (by decide +kernel) (clearNorm 100481 89 (by norm_num) (by decide) (by decide) [shape100481o0,shape100481o1] (by decide +kernel))
private def curve100609a0 : Chart := ⟨100609,26717273,17451900,4570217560791621,6924278754304,23599467701503385465,1325502036044699,2008251350157,345319,2363557686061860252727104,-1051820,-7199248362683738372413399,234666,14,9⟩
private def box100609a0 := curve100609a0.asBox
private theorem pass100609a0 : window curve100609a0 box100609a0 qs29 0 10=true := by decide +kernel
private theorem no100609a0 {u v:ℤ} : ¬ Parameters curve100609a0 u v := by
  apply misses (b:=box100609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100609a0
private def shape100609o0 : Shape 100609:=primeShape curve100609a0 (by
  constructor
  · change Nat.Prime 100609;norm_num
  · decide +kernel) no100609a0
theorem viaConic100609 : PowerfulEuclid.Cube.Primitive.SquareGoal 100609:=squareGoal (by decide +kernel) (clearNorm 100609 100609 (by norm_num) (by decide) (by decide) [shape100609o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,5,3,7,0,3,5,59,3,197,7,3,13,269,3,29,5,3,0,67,3,5,0,3,7,11,3,227,43,3,0]
private def accepted : List ℕ:=[100129,100193,100417,100481,100609]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6257+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6257 {b : ℕ} (lo : 100113≤b) (hi : b<100625) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6257,by omega⟩
  have eq : 16*(6257+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic100129
  · exact viaConic100193
  · exact viaConic100417
  · exact viaConic100481
  · exact viaConic100609
#print axioms conicRange6257
end PrimeQuartic191889.AllSmall

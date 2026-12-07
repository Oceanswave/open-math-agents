import WiderConicSearch
import MixedConic16769
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve16657a0 : Chart := ⟨16657,2140497,199628,14861841401,4708629,21742880522664,6366012218,2016923,2962,27586523855748123,-43,-400479583321124,904129,39,34⟩
private def box16657a0 := curve16657a0.asBox
private theorem pass16657a0 : window curve16657a0 box16657a0 qs29 0 35=true := by decide +kernel
private theorem no16657a0 {u v:ℤ} : ¬ Parameters curve16657a0 u v := by
  apply misses (b:=box16657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤34 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16657a0
private def shape16657o0 : Shape 16657:=primeShape curve16657a0 (by
  constructor
  · change Nat.Prime 16657;norm_num
  · decide +kernel) no16657a0
theorem viaConic16657 : PowerfulEuclid.Cube.Primitive.SquareGoal 16657:=squareGoal (by decide +kernel) (clearNorm 16657 16657 (by norm_num) (by decide) (by decide) [shape16657o0] (by decide +kernel))
private def curve16673a0 : Chart := ⟨16673,1986176,830671,133157805870879,24610126112,187647125467032184,-49814918051183,-9206755905,-304415,21369814591551839038596,-83479,5860193329133439453059,903479,43,42⟩
private def box16673a0 := curve16673a0.asBox
private theorem pass16673a0 : window curve16673a0 box16673a0 qs29 0 43=true := by decide +kernel
private theorem no16673a0 {u v:ℤ} : ¬ Parameters curve16673a0 u v := by
  apply misses (b:=box16673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16673a0
private def shape16673o0 : Shape 16673:=primeShape curve16673a0 (by
  constructor
  · change Nat.Prime 16673;norm_num
  · decide +kernel) no16673a0
theorem viaConic16673 : PowerfulEuclid.Cube.Primitive.SquareGoal 16673:=squareGoal (by decide +kernel) (clearNorm 16673 16673 (by norm_num) (by decide) (by decide) [shape16673o0] (by decide +kernel))
private def curve16993a0 : Chart := ⟨16993,466884,2165399,418253982457,203751936,285141917402334,18443860569,8984905,1757,22092485198210955,21418,269309532143017777,890688,106,29⟩
private def box16993a0 := curve16993a0.asBox
private theorem pass16993a0 : window curve16993a0 box16993a0 qs29 0 30=true := by decide +kernel
private theorem no16993a0 {u v:ℤ} : ¬ Parameters curve16993a0 u v := by
  apply misses (b:=box16993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16993a0
private def shape16993o0 : Shape 16993:=primeShape curve16993a0 (by
  constructor
  · change Nat.Prime 16993;norm_num
  · decide +kernel) no16993a0
theorem viaConic16993 : PowerfulEuclid.Cube.Primitive.SquareGoal 16993:=squareGoal (by decide +kernel) (clearNorm 16993 16993 (by norm_num) (by decide) (by decide) [shape16993o0] (by decide +kernel))
private def shape17009o0 : Shape 17009:=badShape 17009 73 884873 2034160 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve17009a0 : Chart := ⟨17009,1213175,1857152,7122198726616980271122227207165433,1990879470327498017518378932863225,2015906586764908341478335220421362000,129516230519206752460783490930677,36203876683650317347110367138622,-214706313991216,-7870916928032319068953883745439358056278278444429,320305035227957,11742059546571403120138272736020700990032698939697,890060,401,20⟩
private def box17009a0 := curve17009a0.asBox
private theorem pass17009a0 : window curve17009a0 box17009a0 qs29 0 21=true := by decide +kernel
private theorem no17009a0 {u v:ℤ} : ¬ Parameters curve17009a0 u v := by
  apply misses (b:=box17009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17009a0
private def curve17009a1 : Chart := ⟨17009,1213175,1857152,361963143056964019556792065800105424580242524157225268,101180129646509754132281328548428494908081539042667725,102452053398593435087244590266185790770616730557349803825,-111564430746905473272324219382359498607294576595370709,-31185781711301162365288649847700743585545038424191668,5149334184288428957467453,-162604720082183218221652387296616355172988345947701152351686019655531099535688660,-6336087799812006486273550,200079805705393045799704664359897113015693515634545067208753925550832115606294883,890060,98,88⟩
private def box17009a1 := curve17009a1.asBox
private theorem pass17009a1 : window curve17009a1 box17009a1 qs29 0 89=true := by decide +kernel
private theorem no17009a1 {u v:ℤ} : ¬ Parameters curve17009a1 u v := by
  apply misses (b:=box17009a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤88 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17009a1
private def shape17009o1 : Shape 17009:=doubleShape curve17009a0 curve17009a1 73 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no17009a0 no17009a1
theorem viaConic17009 : PowerfulEuclid.Cube.Primitive.SquareGoal 17009:=squareGoal (by decide +kernel) (clearNorm 17009 73 (by norm_num) (by decide) (by decide) [shape17009o0,shape17009o1] (by decide +kernel))
private def curve17041a0 : Chart := ⟨17041,1991889,990460,53230365,17997824,55686290619,-19456214,-6578379,77,-1567248652353,-76,1546894773751,888806,102,24⟩
private def box17041a0 := curve17041a0.asBox
private theorem pass17041a0 : window curve17041a0 box17041a0 qs29 0 25=true := by decide +kernel
private theorem no17041a0 {u v:ℤ} : ¬ Parameters curve17041a0 u v := by
  apply misses (b:=box17041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17041a0
private def shape17041o0 : Shape 17041:=primeShape curve17041a0 (by
  constructor
  · change Nat.Prime 17041;norm_num
  · decide +kernel) no17041a0
theorem viaConic17041 : PowerfulEuclid.Cube.Primitive.SquareGoal 17041:=squareGoal (by decide +kernel) (clearNorm 17041 17041 (by norm_num) (by decide) (by decide) [shape17041o0] (by decide +kernel))
private def curve17137a0 : Chart := ⟨17137,1396512,1755703,4485001209543,381170192,5299543860001872,-572616043040,-48665353,-19169,12969967720396744721,-56933,38521528103988098868,885069,101,20⟩
private def box17137a0 := curve17137a0.asBox
private theorem pass17137a0 : window curve17137a0 box17137a0 qs29 0 21=true := by decide +kernel
private theorem no17137a0 {u v:ℤ} : ¬ Parameters curve17137a0 u v := by
  apply misses (b:=box17137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17137a0
private def shape17137o0 : Shape 17137:=primeShape curve17137a0 (by
  constructor
  · change Nat.Prime 17137;norm_num
  · decide +kernel) no17137a0
theorem viaConic17137 : PowerfulEuclid.Cube.Primitive.SquareGoal 17137:=squareGoal (by decide +kernel) (clearNorm 17137 17137 (by norm_num) (by decide) (by decide) [shape17137o0] (by decide +kernel))
private def shape17153o0 : Shape 17153:=badShape 17153 17 1340831 1802504 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve17153a0 : Chart := ⟨17153,1658239,1515616,92801178372260401629156200241068306993701,9280913107103807820778018029940365460365,107365171821840448222586977857322737932356628,-38720242747914216142835673577198887711580,-3872356092159017371666400731362703040399,-4582031113666386339,205260809750008106296941244200592038463929200196678635630117431,3613054406484317785,-161853652833969515769960751902101550922678547441492454650245706,884450,55,40⟩
private def box17153a0 := curve17153a0.asBox
private theorem pass17153a0 : window curve17153a0 box17153a0 qs29 0 41=true := by decide +kernel
private theorem no17153a0 {u v:ℤ} : ¬ Parameters curve17153a0 u v := by
  apply misses (b:=box17153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤40 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17153a0
private def curve17153a1 : Chart := ⟨17153,1658239,1515616,1759177050586862000683531331749511049473681775519547627816,175932780416181722989882067494522158172624559418564231105,2035258060598878814594926622288862706891284370961890027424543,-415961271575288850713847673935350410027351320287527433761,-41599691758869721030597619996406371337514438337001132044,-295447544423698915424960677,142181540226172563566863291642210712153910637437126436240986730694226575430833781142127,1427390859686914547211505150,-686919335650321400602866839444111574077165050389422051880956773192562265771100376217037,884450,109,19⟩
private def box17153a1 := curve17153a1.asBox
private theorem pass17153a1 : window curve17153a1 box17153a1 qs29 0 20=true := by decide +kernel
private theorem no17153a1 {u v:ℤ} : ¬ Parameters curve17153a1 u v := by
  apply misses (b:=box17153a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17153a1
private def shape17153o1 : Shape 17153:=doubleShape curve17153a0 curve17153a1 17 1009 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no17153a0 no17153a1
theorem viaConic17153 : PowerfulEuclid.Cube.Primitive.SquareGoal 17153:=squareGoal (by decide +kernel) (clearNorm 17153 17 (by norm_num) (by decide) (by decide) [shape17153o0,shape17153o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,5,23,3,11,0,3,53,67,3,7,5,3,61,13,3,5,7,3,0,0,3,0,37,3,23,5,3,0,0]
private def accepted : List ℕ:=[16657,16673,16769,16993,17009,17041,17137,17153]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1041+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1041 {b : ℕ} (lo : 16657≤b) (hi : b<17169) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1041,by omega⟩
  have eq : 16*(1041+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic16657
  · exact viaConic16673
  · exact viaConic16769
  · exact viaConic16993
  · exact viaConic17009
  · exact viaConic17041
  · exact viaConic17137
  · exact viaConic17153
#print axioms conicRange1041
end PrimeQuartic191889.AllSmall

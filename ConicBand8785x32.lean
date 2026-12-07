import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve140593a0 : Chart := ⟨140593,49013604,19408321,8616522498092069,2734950315921408,48555384754802933298,-3442724701085720,-1092747220349011,18218,-353434033319287728697245,1349589,-26182384652176100915840717,182581,14,6⟩
private def box140593a0 := curve140593a0.asBox
private theorem pass140593a0 : window curve140593a0 box140593a0 qs29 0 7=true := by decide +kernel
private theorem no140593a0 {u v:ℤ} : ¬ Parameters curve140593a0 u v := by
  apply misses (b:=box140593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140593a0
private def shape140593o0 : Shape 140593:=primeShape curve140593a0 (by
  constructor
  · change Nat.Prime 140593;norm_num
  · decide +kernel) no140593a0
theorem viaConic140593 : PowerfulEuclid.Cube.Primitive.SquareGoal 140593:=squareGoal (by decide +kernel) (clearNorm 140593 140593 (by norm_num) (by decide) (by decide) [shape140593o0] (by decide +kernel))
private def curve140641a0 : Chart := ⟨140641,52716375,1687436,2871235704751960577725416971729589422091162701,1567368307126327429856891414895668151146017425,17026458436811831040550485689696539350020220616320,1036145304717791664378575803180969578365763748,565617552576622495730810719491691651561406201,251212244180167201678,1543536640464699994061667734286701503487150961855149688244031813259999,612186949541531947221,3761492559868902908404985780324141824918830924207176273660450437632010,182534,16,5⟩
private def box140641a0 := curve140641a0.asBox
private theorem pass140641a0 : window curve140641a0 box140641a0 qs29 0 6=true := by decide +kernel
private theorem no140641a0 {u v:ℤ} : ¬ Parameters curve140641a0 u v := by
  apply misses (b:=box140641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140641a0
private def curve140641a1 : Chart := ⟨140641,52716375,1687436,11221133832679919255022138832711949721293761947095031240687313436,6125463509169358974007425536953245786108044731691221798591393425,66541443643497185004047357513812619525227978580579352051282631399995,3370228004339042901239717527419454783042623116898841736594925675,1839761379374713987105432120007880749829616012039092642987651041,610924918510262199343779757130,12209632696226488760609749967386744342092302154652806630812257062069515484769053315324069711359539,-748787478411688049930909290721,-14964883248229724805184468819883028751587645761338178622837816392070324463441920351476525025127074,182534,12,8⟩
private def box140641a1 := curve140641a1.asBox
private theorem pass140641a1 : window curve140641a1 box140641a1 qs29 0 9=true := by decide +kernel
private theorem no140641a1 {u v:ℤ} : ¬ Parameters curve140641a1 u v := by
  apply misses (b:=box140641a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140641a1
private def shape140641o0 : Shape 140641:=doubleShape curve140641a0 curve140641a1 17 8273 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no140641a0 no140641a1
private def shape140641o1 : Shape 140641:=badShape 140641 17 3632489 52618140 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic140641 : PowerfulEuclid.Cube.Primitive.SquareGoal 140641:=squareGoal (by decide +kernel) (clearNorm 140641 17 (by norm_num) (by decide) (by decide) [shape140641o0,shape140641o1] (by decide +kernel))
private def curve140689a0 : Chart := ⟨140689,52662375,3374488,3708209972289337,2958671601401625,13751826708546868500,1306403749573681,1042341103311898,-289122,-1400730648258125071520917,439811,2130784745336066594139104,182487,17,10⟩
private def box140689a0 := curve140689a0.asBox
private theorem pass140689a0 : window curve140689a0 box140689a0 qs29 0 11=true := by decide +kernel
private theorem no140689a0 {u v:ℤ} : ¬ Parameters curve140689a0 u v := by
  apply misses (b:=box140689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140689a0
private def shape140689o0 : Shape 140689:=primeShape curve140689a0 (by
  constructor
  · change Nat.Prime 140689;norm_num
  · decide +kernel) no140689a0
theorem viaConic140689 : PowerfulEuclid.Cube.Primitive.SquareGoal 140689:=squareGoal (by decide +kernel) (clearNorm 140689 140689 (by norm_num) (by decide) (by decide) [shape140689o0] (by decide +kernel))
private def shape140753o0 : Shape 140753:=badShape 140753 41 16579591 50136136 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve140753a0 : Chart := ⟨140753,43952816,29268839,5641632347950451247717492330634823984699187003,2957167299490011124373175944276869105901436560,6162132676893590094672671968086187804912263631052,1555557612913549300176971227420516407245662708,815374668477260623666664305755891368885051827,-171855446706563990049,-291995168697930346910705137066890889937208078681409961098617830181488,248925309125624898106,422942589392746384408158370903526637369687994596138972497633140544321,182425,40,12⟩
private def box140753a0 := curve140753a0.asBox
private theorem pass140753a0 : window curve140753a0 box140753a0 qs29 0 13=true := by decide +kernel
private theorem no140753a0 {u v:ℤ} : ¬ Parameters curve140753a0 u v := by
  apply misses (b:=box140753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140753a0
private def curve140753a1 : Chart := ⟨140753,43952816,29268839,9678301876141604662471153623683337872010614361594919532315772723,5073063265645480193245996722361024258658438710720901544543390800,10571227717819818791066290759927547606527180128714846515523467844892,2269869089392868796093965356707775802859693762583980010853512267,1189794412551824287061949576477306302224023204031766121532342987,101221872082782414373717227232,250958228554884031343003870684054059786077078721475321210572959623955135035342414729677156571467,-590896720296692958328639582781,-1465003473392315138713537584796807171507481369208771783813847609105549964177128808266192643672529,182425,34,15⟩
private def box140753a1 := curve140753a1.asBox
private theorem pass140753a1 : window curve140753a1 box140753a1 qs29 0 16=true := by decide +kernel
private theorem no140753a1 {u v:ℤ} : ¬ Parameters curve140753a1 u v := by
  apply misses (b:=box140753a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140753a1
private def shape140753o1 : Shape 140753:=doubleShape curve140753a0 curve140753a1 41 3433 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no140753a0 no140753a1
theorem viaConic140753 : PowerfulEuclid.Cube.Primitive.SquareGoal 140753:=squareGoal (by decide +kernel) (clearNorm 140753 41 (by norm_num) (by decide) (by decide) [shape140753o0,shape140753o1] (by decide +kernel))
private def curve140897a0 : Chart := ⟨140897,43559593,29994068,1080502109,17928064,7048341186887,-134200378,-2226699,-168,147070077269917,-373,326530588224280,182285,17,4⟩
private def box140897a0 := curve140897a0.asBox
private theorem pass140897a0 : window curve140897a0 box140897a0 qs29 0 5=true := by decide +kernel
private theorem no140897a0 {u v:ℤ} : ¬ Parameters curve140897a0 u v := by
  apply misses (b:=box140897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140897a0
private def shape140897o0 : Shape 140897:=primeShape curve140897a0 (by
  constructor
  · change Nat.Prime 140897;norm_num
  · decide +kernel) no140897a0
theorem viaConic140897 : PowerfulEuclid.Cube.Primitive.SquareGoal 140897:=squareGoal (by decide +kernel) (clearNorm 140897 140897 (by norm_num) (by decide) (by decide) [shape140897o0] (by decide +kernel))
private def curve140929a0 : Chart := ⟨140929,49605308,18392985,2727234466774857,36289131132892,19111482249532043710,-336789674185030,-4481391240687,-192821,455077111826638261244083,534081,-1260485315196388304196644,182254,24,2⟩
private def box140929a0 := curve140929a0.asBox
private theorem pass140929a0 : window curve140929a0 box140929a0 qs29 0 3=true := by decide +kernel
private theorem no140929a0 {u v:ℤ} : ¬ Parameters curve140929a0 u v := by
  apply misses (b:=box140929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140929a0
private def shape140929o0 : Shape 140929:=primeShape curve140929a0 (by
  constructor
  · change Nat.Prime 140929;norm_num
  · decide +kernel) no140929a0
theorem viaConic140929 : PowerfulEuclid.Cube.Primitive.SquareGoal 140929:=squareGoal (by decide +kernel) (clearNorm 140929 140929 (by norm_num) (by decide) (by decide) [shape140929o0] (by decide +kernel))
private def curve140977a0 : Chart := ⟨140977,48391497,21450232,360894164977213241027,174966473451273788592,1453405004145480636550377,-56879456351933913056,-27575945680229819413,-116726553,26738182817436194135957228682092,-126683638,29019020829150218339929290483249,182207,14,10⟩
private def box140977a0 := curve140977a0.asBox
private theorem pass140977a0 : window curve140977a0 box140977a0 qs29 0 11=true := by decide +kernel
private theorem no140977a0 {u v:ℤ} : ¬ Parameters curve140977a0 u v := by
  apply misses (b:=box140977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass140977a0
private def shape140977o0 : Shape 140977:=primeShape curve140977a0 (by
  constructor
  · change Nat.Prime 140977;norm_num
  · decide +kernel) no140977a0
theorem viaConic140977 : PowerfulEuclid.Cube.Primitive.SquareGoal 140977:=squareGoal (by decide +kernel) (clearNorm 140977 140977 (by norm_num) (by decide) (by decide) [shape140977o0] (by decide +kernel))
private def curve141041a0 : Chart := ⟨141041,35056289,39707980,201342596997957598305,32004824809366096189,934602388711556732981216,-8077879679834706934,-1284035906156860605,20429516,-766031587987950797665539791709,-210087517,7877507928428437022185090009222,182145,17,6⟩
private def box141041a0 := curve141041a0.asBox
private theorem pass141041a0 : window curve141041a0 box141041a0 qs29 0 7=true := by decide +kernel
private theorem no141041a0 {u v:ℤ} : ¬ Parameters curve141041a0 u v := by
  apply misses (b:=box141041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141041a0
private def shape141041o0 : Shape 141041:=primeShape curve141041a0 (by
  constructor
  · change Nat.Prime 141041;norm_num
  · decide +kernel) no141041a0
theorem viaConic141041 : PowerfulEuclid.Cube.Primitive.SquareGoal 141041:=squareGoal (by decide +kernel) (clearNorm 141041 141041 (by norm_num) (by decide) (by decide) [shape141041o0] (by decide +kernel))
private def ws : Array ℕ:=#[367,3,0,7,3,0,11,3,0,5,3,23,0,3,5,103,3,7,61,3,13,0,3,0,5,3,0,277,3,5,0,3]
private def accepted : List ℕ:=[140593,140641,140689,140753,140897,140929,140977,141041]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8785+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8785 {b : ℕ} (lo : 140561≤b) (hi : b<141073) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8785,by omega⟩
  have eq : 16*(8785+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic140593
  · exact viaConic140641
  · exact viaConic140689
  · exact viaConic140753
  · exact viaConic140897
  · exact viaConic140929
  · exact viaConic140977
  · exact viaConic141041
#print axioms conicRange8785
end PrimeQuartic191889.AllSmall

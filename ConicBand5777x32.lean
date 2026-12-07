import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve92497a0 : Chart := ⟨92497,28129337,341352,10832161424528937741786617046513229115109893,7529258163595954540697109296295051350318128,40623287609135995984911139599852758442841774167,-2380027561475341696943783298399947120314066,-1654318214483299753917006057214764783023379,-3331156742210316234,29732881415070526000289632742242609859398726881528168435451015163,44418100620838648051,-396462316440192164938342782003899893044666901066884109665353124621,249938,17,12⟩
private def box92497a0 := curve92497a0.asBox
private theorem pass92497a0 : window curve92497a0 box92497a0 qs29 0 13=true := by decide +kernel
private theorem no92497a0 {u v:ℤ} : ¬ Parameters curve92497a0 u v := by
  apply misses (b:=box92497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92497a0
private def curve92497a1 : Chart := ⟨92497,28129337,341352,204938469136168638165276881145539885796248670594022983391757,142449376530394930252818838236278812426856522179811896805264,768570006448159554262309473509903624352517010512194459717312687,55563772914980064367518212532458539087891886249295433781842,38621469374577604523526227353243833628715451250513984543077,-204830019780025675681786077,-42682050857677829352525591865433596299558491934914360166857163064503044752176541044732563,-23597677930836997055048708690,-4917234742489171390144945621742486449148791196210678997241681851226340706578864408259699097,249938,69,3⟩
private def box92497a1 := curve92497a1.asBox
private theorem pass92497a1 : window curve92497a1 box92497a1 qs29 0 4=true := by decide +kernel
private theorem no92497a1 {u v:ℤ} : ¬ Parameters curve92497a1 u v := by
  apply misses (b:=box92497a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92497a1
private def shape92497o0 : Shape 92497:=doubleShape curve92497a0 curve92497a1 17 5441 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no92497a0 no92497a1
private def curve92497a2 : Chart := ⟨92497,28020592,2494503,3897037583143019693431438989830963151269789183,3180934350457465884609161441397530356877793112,8954283475124379145334400864899822399185776611592,-541730821170214259709499354146290588739219094,-442184644360568383212307515950753903839584369,-95292690253182282845,118614935738848367921590410820844777060045658749867864671586240775527,-1144808191404527957773,1424992302095496539538768588805395178869612394980220709589894786850946,249938,44,8⟩
private def box92497a2 := curve92497a2.asBox
private theorem pass92497a2 : window curve92497a2 box92497a2 qs29 0 9=true := by decide +kernel
private theorem no92497a2 {u v:ℤ} : ¬ Parameters curve92497a2 u v := by
  apply misses (b:=box92497a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92497a2
private def curve92497a3 : Chart := ⟨92497,28020592,2494503,89052183018145793991594512101926124575661160680824989385987399623,72688328480729901511230506210413488855282875874970966627224366648,204616577031927353266468087804278154695944345617462650510007199991824,2735448250335133601200640457002107093699134038714910899308723081,2232793787007807018226763880879912994915136532827605753221946943,1892599818799804793418624715335,11895523035483544153454073288434076295496173577628142948639299705771725450714716074130439048094679,-1198187558411665807521240614351,-7530946352385450891492041258012844143655592190605780878960024835293073619105267087864707581261398,249938,25,15⟩
private def box92497a3 := curve92497a3.asBox
private theorem pass92497a3 : window curve92497a3 box92497a3 qs29 0 16=true := by decide +kernel
private theorem no92497a3 {u v:ℤ} : ¬ Parameters curve92497a3 u v := by
  apply misses (b:=box92497a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92497a3
private def shape92497o1 : Shape 92497:=doubleShape curve92497a2 curve92497a3 17 5441 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no92497a2 no92497a3
theorem viaConic92497 : PowerfulEuclid.Cube.Primitive.SquareGoal 92497:=squareGoal (by decide +kernel) (clearNorm 92497 17 (by norm_num) (by decide) (by decide) [shape92497o0,shape92497o1] (by decide +kernel))
private def curve92593a0 : Chart := ⟨92593,27105471,7690004,7117094984538920,551499215947407,36115962183182556399,-1969829461341223,-152640846558853,272383,-2722732999962794144060949,1273448,-12729351293350246811167097,249743,12,10⟩
private def box92593a0 := curve92593a0.asBox
private theorem pass92593a0 : window curve92593a0 box92593a0 qs29 0 11=true := by decide +kernel
private theorem no92593a0 {u v:ℤ} : ¬ Parameters curve92593a0 u v := by
  apply misses (b:=box92593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92593a0
private def shape92593o0 : Shape 92593:=primeShape curve92593a0 (by
  constructor
  · change Nat.Prime 92593;norm_num
  · decide +kernel) no92593a0
theorem viaConic92593 : PowerfulEuclid.Cube.Primitive.SquareGoal 92593:=squareGoal (by decide +kernel) (clearNorm 92593 92593 (by norm_num) (by decide) (by decide) [shape92593o0] (by decide +kernel))
private def curve92641a0 : Chart := ⟨92641,27889264,4155345,66356510,895973,349692921162,9216723,124448,25,1214282814682,-132,-6411413261521,249646,12,9⟩
private def box92641a0 := curve92641a0.asBox
private theorem pass92641a0 : window curve92641a0 box92641a0 qs29 0 10=true := by decide +kernel
private theorem no92641a0 {u v:ℤ} : ¬ Parameters curve92641a0 u v := by
  apply misses (b:=box92641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92641a0
private def shape92641o0 : Shape 92641:=primeShape curve92641a0 (by
  constructor
  · change Nat.Prime 92641;norm_num
  · decide +kernel) no92641a0
theorem viaConic92641 : PowerfulEuclid.Cube.Primitive.SquareGoal 92641:=squareGoal (by decide +kernel) (clearNorm 92641 92641 (by norm_num) (by decide) (by decide) [shape92641o0] (by decide +kernel))
private def curve92657a0 : Chart := ⟨92657,18304297,21457928,7108272200732939,76738251376,30411306671326085041,-81231560313185,-876945581,-361872,125762397088372607970569,-1391657,483646483410745673858431,249614,26,6⟩
private def box92657a0 := curve92657a0.asBox
private theorem pass92657a0 : window curve92657a0 box92657a0 qs29 0 7=true := by decide +kernel
private theorem no92657a0 {u v:ℤ} : ¬ Parameters curve92657a0 u v := by
  apply misses (b:=box92657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92657a0
private def shape92657o0 : Shape 92657:=primeShape curve92657a0 (by
  constructor
  · change Nat.Prime 92657;norm_num
  · decide +kernel) no92657a0
theorem viaConic92657 : PowerfulEuclid.Cube.Primitive.SquareGoal 92657:=squareGoal (by decide +kernel) (clearNorm 92657 92657 (by norm_num) (by decide) (by decide) [shape92657o0] (by decide +kernel))
private def curve92737a0 : Chart := ⟨92737,23169312,16147297,20349741200279713,657311688,97952483033809488108,-420749717789004,-13590527,-177675,359837745092428947929396,-3015206,6106570581281341316281989,249452,19,7⟩
private def box92737a0 := curve92737a0.asBox
private theorem pass92737a0 : window curve92737a0 box92737a0 qs29 0 8=true := by decide +kernel
private theorem no92737a0 {u v:ℤ} : ¬ Parameters curve92737a0 u v := by
  apply misses (b:=box92737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92737a0
private def shape92737o0 : Shape 92737:=primeShape curve92737a0 (by
  constructor
  · change Nat.Prime 92737;norm_num
  · decide +kernel) no92737a0
theorem viaConic92737 : PowerfulEuclid.Cube.Primitive.SquareGoal 92737:=squareGoal (by decide +kernel) (clearNorm 92737 92737 (by norm_num) (by decide) (by decide) [shape92737o0] (by decide +kernel))
private def curve92753a0 : Chart := ⟨92753,27836071,4808144,193389317873131647188,67049178371360503441,889507168580472728701613,-21425310307542323565,-7428277157555141203,-44756824,4410657677551299955005752381665,334758663,-32989513891507545013687428415279,249420,42,3⟩
private def box92753a0 := curve92753a0.asBox
private theorem pass92753a0 : window curve92753a0 box92753a0 qs29 0 4=true := by decide +kernel
private theorem no92753a0 {u v:ℤ} : ¬ Parameters curve92753a0 u v := by
  apply misses (b:=box92753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92753a0
private def shape92753o0 : Shape 92753:=primeShape curve92753a0 (by
  constructor
  · change Nat.Prime 92753;norm_num
  · decide +kernel) no92753a0
theorem viaConic92753 : PowerfulEuclid.Cube.Primitive.SquareGoal 92753:=squareGoal (by decide +kernel) (clearNorm 92753 92753 (by norm_num) (by decide) (by decide) [shape92753o0] (by decide +kernel))
private def curve92801a0 : Chart := ⟨92801,19402724,20560615,20669477202675,93202242496,90608978346728446,-1251207758506,-5641911877,48355,-265223839522617524256,40556,-222446862489489738677,249323,13,12⟩
private def box92801a0 := curve92801a0.asBox
private theorem pass92801a0 : window curve92801a0 box92801a0 qs29 0 13=true := by decide +kernel
private theorem no92801a0 {u v:ℤ} : ¬ Parameters curve92801a0 u v := by
  apply misses (b:=box92801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92801a0
private def shape92801o0 : Shape 92801:=primeShape curve92801a0 (by
  constructor
  · change Nat.Prime 92801;norm_num
  · decide +kernel) no92801a0
theorem viaConic92801 : PowerfulEuclid.Cube.Primitive.SquareGoal 92801:=squareGoal (by decide +kernel) (clearNorm 92801 92801 (by norm_num) (by decide) (by decide) [shape92801o0] (by decide +kernel))
private def curve92849a0 : Chart := ⟨92849,28194815,2344732,13478874111145072483488,571243606398885572867,71253963040598957255497091,3962711869607454309877,167942351924075239595,-177449656,-3717261079370218738617763771747481,-6242354487,-130766448925418869660598710084137508,249227,48,2⟩
private def box92849a0 := curve92849a0.asBox
private theorem pass92849a0 : window curve92849a0 box92849a0 qs29 0 3=true := by decide +kernel
private theorem no92849a0 {u v:ℤ} : ¬ Parameters curve92849a0 u v := by
  apply misses (b:=box92849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92849a0
private def shape92849o0 : Shape 92849:=primeShape curve92849a0 (by
  constructor
  · change Nat.Prime 92849;norm_num
  · decide +kernel) no92849a0
theorem viaConic92849 : PowerfulEuclid.Cube.Primitive.SquareGoal 92849:=squareGoal (by decide +kernel) (clearNorm 92849 92849 (by norm_num) (by decide) (by decide) [shape92849o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,7,5,3,0,71,3,5,7,3,0,11,3,0,0,3,59,5,3,0,0,3,5,0,3,13,0,3,293,7,3,19]
private def accepted : List ℕ:=[92497,92593,92641,92657,92737,92753,92801,92849]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5777+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5777 {b : ℕ} (lo : 92433≤b) (hi : b<92945) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5777,by omega⟩
  have eq : 16*(5777+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic92497
  · exact viaConic92593
  · exact viaConic92641
  · exact viaConic92657
  · exact viaConic92737
  · exact viaConic92753
  · exact viaConic92801
  · exact viaConic92849
#print axioms conicRange5777
end PrimeQuartic191889.AllSmall

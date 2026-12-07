import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve136481a0 : Chart := ⟨136481,42685679,26836040,23975848783020912631738965,1671521933157973436976293,149222177934588686615591473948,-2711101209774982584689282,-189009581106434469679525,-15060613413,254125224420404478122783785773880008568,55468592084,-935949155926347083329094935558359017101,186691,9,8⟩
private def box136481a0 := curve136481a0.asBox
private theorem pass136481a0 : window curve136481a0 box136481a0 qs29 0 9=true := by decide +kernel
private theorem no136481a0 {u v:ℤ} : ¬ Parameters curve136481a0 u v := by
  apply misses (b:=box136481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136481a0
private def shape136481o0 : Shape 136481:=primeShape curve136481a0 (by
  constructor
  · change Nat.Prime 136481;norm_num
  · decide +kernel) no136481a0
theorem viaConic136481 : PowerfulEuclid.Cube.Primitive.SquareGoal 136481:=squareGoal (by decide +kernel) (clearNorm 136481 136481 (by norm_num) (by decide) (by decide) [shape136481o0] (by decide +kernel))
private def curve136657a0 : Chart := ⟨136657,29074383,41313052,1600276954648295968628,5159070466175699127,8589136155203084256550071,634329338132938374405,2044989615506680937,-209821512,-714363319548547556186686927189769,369752983,1258869816689042218976039006979994,186511,12,7⟩
private def box136657a0 := curve136657a0.asBox
private theorem pass136657a0 : window curve136657a0 box136657a0 qs29 0 8=true := by decide +kernel
private theorem no136657a0 {u v:ℤ} : ¬ Parameters curve136657a0 u v := by
  apply misses (b:=box136657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136657a0
private def shape136657o0 : Shape 136657:=primeShape curve136657a0 (by
  constructor
  · change Nat.Prime 136657;norm_num
  · decide +kernel) no136657a0
theorem viaConic136657 : PowerfulEuclid.Cube.Primitive.SquareGoal 136657:=squareGoal (by decide +kernel) (clearNorm 136657 136657 (by norm_num) (by decide) (by decide) [shape136657o0] (by decide +kernel))
private def shape136673o0 : Shape 136673:=badShape 136673 97 14914609 48275656 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve136673a0 : Chart := ⟨136673,40560559,30130144,16273410183533441374135321967067944500857225106325,7339067576029497995388015280034065924961031914133,36874777619605216110378107930582969387619629381597368,4038428304657430699169926608649523416090042430328,1821271503303050700092781579375528851210473519925,19492240796839648833443,178371302458462903462730481967769066130582900960318880186697720982581050514,8745014809805680963435,80024646622285342703064533918535449436879462034485408385540553646725824823,186494,21,11⟩
private def box136673a0 := curve136673a0.asBox
private theorem pass136673a0 : window curve136673a0 box136673a0 qs29 0 12=true := by decide +kernel
private theorem no136673a0 {u v:ℤ} : ¬ Parameters curve136673a0 u v := by
  apply misses (b:=box136673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136673a0
private def curve136673a1 : Chart := ⟨136673,40560559,30130144,174483969585414289951957652273142867967377527401441131837721031524324543,78689692527813183724965367646444263985765506542904133977080783800102025,395372420659472470347988761895467058760178263589165832574840626534993021204,-33555921399836615658583963493336741740915039978253631671969463479755620,-15133224809789854027577359455098589997884191785163286777384770709836093,2055469463228063301964424569637542,-156289944224118078570550580835150627558432433990837536464192132255373129103350023206653639071001558867706323,2063125034320838878417383351015179,-156872044226331008495015033626600802503896670942376886995818136824735689489766805887767638630155779731599448,186494,20,12⟩
private def box136673a1 := curve136673a1.asBox
private theorem pass136673a1 : window curve136673a1 box136673a1 qs29 0 13=true := by decide +kernel
private theorem no136673a1 {u v:ℤ} : ¬ Parameters curve136673a1 u v := by
  apply misses (b:=box136673a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136673a1
private def shape136673o1 : Shape 136673:=doubleShape curve136673a0 curve136673a1 97 1409 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no136673a0 no136673a1
theorem viaConic136673 : PowerfulEuclid.Cube.Primitive.SquareGoal 136673:=squareGoal (by decide +kernel) (clearNorm 136673 97 (by norm_num) (by decide) (by decide) [shape136673o0,shape136673o1] (by decide +kernel))
private def curve136753a0 : Chart := ⟨136753,48862396,13035969,877846223731,385592261252,4643706299794254,-304064880988,-133559912725,2673,-4299436314734847298,12442,-20012565143258873955,186412,16,6⟩
private def box136753a0 := curve136753a0.asBox
private theorem pass136753a0 : window curve136753a0 box136753a0 qs29 0 7=true := by decide +kernel
private theorem no136753a0 {u v:ℤ} : ¬ Parameters curve136753a0 u v := by
  apply misses (b:=box136753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136753a0
private def shape136753o0 : Shape 136753:=primeShape curve136753a0 (by
  constructor
  · change Nat.Prime 136753;norm_num
  · decide +kernel) no136753a0
theorem viaConic136753 : PowerfulEuclid.Cube.Primitive.SquareGoal 136753:=squareGoal (by decide +kernel) (clearNorm 136753 136753 (by norm_num) (by decide) (by decide) [shape136753o0] (by decide +kernel))
private def curve136769a0 : Chart := ⟨136769,36375820,35144953,12749652182767885,171133249899742,75885383890491667700,-4004929148661303,-53756489275445,-1118621,26664755378579065029786541,930325,-22176312216180966273506544,186396,10,9⟩
private def box136769a0 := curve136769a0.asBox
private theorem pass136769a0 : window curve136769a0 box136769a0 qs29 0 10=true := by decide +kernel
private theorem no136769a0 {u v:ℤ} : ¬ Parameters curve136769a0 u v := by
  apply misses (b:=box136769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136769a0
private def shape136769o0 : Shape 136769:=primeShape curve136769a0 (by
  constructor
  · change Nat.Prime 136769;norm_num
  · decide +kernel) no136769a0
theorem viaConic136769 : PowerfulEuclid.Cube.Primitive.SquareGoal 136769:=squareGoal (by decide +kernel) (clearNorm 136769 136769 (by norm_num) (by decide) (by decide) [shape136769o0] (by decide +kernel))
private def curve136849a0 : Chart := ⟨136849,38363985,33031268,84963033555407579377,245282549950062720,524937810983752812151815,-33390516083654848102,-96396168856263407,-65011938,13412016829584094850521444727755,-58900163,12151152568644337427737867612257,186314,13,6⟩
private def box136849a0 := curve136849a0.asBox
private theorem pass136849a0 : window curve136849a0 box136849a0 qs29 0 7=true := by decide +kernel
private theorem no136849a0 {u v:ℤ} : ¬ Parameters curve136849a0 u v := by
  apply misses (b:=box136849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136849a0
private def shape136849o0 : Shape 136849:=primeShape curve136849a0 (by
  constructor
  · change Nat.Prime 136849;norm_num
  · decide +kernel) no136849a0
theorem viaConic136849 : PowerfulEuclid.Cube.Primitive.SquareGoal 136849:=squareGoal (by decide +kernel) (clearNorm 136849 136849 (by norm_num) (by decide) (by decide) [shape136849o0] (by decide +kernel))
private def curve136897a0 : Chart := ⟨136897,50649128,472833,5844463792552373225265230319,1909149007328268199238191724,39177805461726333268147894669072,1096729638094405040288941810,358257040199922008773842039,-564719253778,-4151715715610718277537972922402322331228005,-455067106663,-3345572593373969190573122412466738054713922,186265,11,6⟩
private def box136897a0 := curve136897a0.asBox
private theorem pass136897a0 : window curve136897a0 box136897a0 qs29 0 7=true := by decide +kernel
private theorem no136897a0 {u v:ℤ} : ¬ Parameters curve136897a0 u v := by
  apply misses (b:=box136897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass136897a0
private def shape136897o0 : Shape 136897:=primeShape curve136897a0 (by
  constructor
  · change Nat.Prime 136897;norm_num
  · decide +kernel) no136897a0
theorem viaConic136897 : PowerfulEuclid.Cube.Primitive.SquareGoal 136897:=squareGoal (by decide +kernel) (clearNorm 136897 136897 (by norm_num) (by decide) (by decide) [shape136897o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,13,311,3,29,7,3,11,5,3,0,0,3,5,13,3,0,0,3,7,47,3,0,5,3,0,7,3,5,11]
private def accepted : List ℕ:=[136481,136657,136673,136753,136769,136849,136897]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8529+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8529 {b : ℕ} (lo : 136465≤b) (hi : b<136977) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8529,by omega⟩
  have eq : 16*(8529+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic136481
  · exact viaConic136657
  · exact viaConic136673
  · exact viaConic136753
  · exact viaConic136769
  · exact viaConic136849
  · exact viaConic136897
#print axioms conicRange8529
end PrimeQuartic191889.AllSmall

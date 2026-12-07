import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape86897o0 : Shape 86897:=badShape 86897 113 8962783 23996572 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape86897o1 : Shape 86897:=badShape 86897 113 17588972 18622433 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic86897 : PowerfulEuclid.Cube.Primitive.SquareGoal 86897:=squareGoal (by decide +kernel) (clearNorm 86897 113 (by norm_num) (by decide) (by decide) [shape86897o0,shape86897o1] (by decide +kernel))
private def curve86929a0 : Chart := ⟨86929,25629308,175185,9925781888048401264,22777908078346681,50248744120158744903030,3618809446114017703,8304525512079821,20573982,376915983865308376539645814157,-44512295,-815466615263289659848239085427,261851,17,6⟩
private def box86929a0 := curve86929a0.asBox
private theorem pass86929a0 : window curve86929a0 box86929a0 qs29 0 7=true := by decide +kernel
private theorem no86929a0 {u v:ℤ} : ¬ Parameters curve86929a0 u v := by
  apply misses (b:=box86929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86929a0
private def shape86929o0 : Shape 86929:=primeShape curve86929a0 (by
  constructor
  · change Nat.Prime 86929;norm_num
  · decide +kernel) no86929a0
theorem viaConic86929 : PowerfulEuclid.Cube.Primitive.SquareGoal 86929:=squareGoal (by decide +kernel) (clearNorm 86929 86929 (by norm_num) (by decide) (by decide) [shape86929o0] (by decide +kernel))
private def curve86993a0 : Chart := ⟨86993,19658639,16488844,12875175355098461627910249,7782529965376947417637,57057074453089475897260876748,-3607894646467723719621076,-2180828409994374007339,7408050647,-118444292279880475712241641295898279343,-92800895875,1483755573310574098727163172530582765858,261706,26,6⟩
private def box86993a0 := curve86993a0.asBox
private theorem pass86993a0 : window curve86993a0 box86993a0 qs29 0 7=true := by decide +kernel
private theorem no86993a0 {u v:ℤ} : ¬ Parameters curve86993a0 u v := by
  apply misses (b:=box86993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86993a0
private def shape86993o0 : Shape 86993:=primeShape curve86993a0 (by
  constructor
  · change Nat.Prime 86993;norm_num
  · decide +kernel) no86993a0
theorem viaConic86993 : PowerfulEuclid.Cube.Primitive.SquareGoal 86993:=squareGoal (by decide +kernel) (clearNorm 86993 86993 (by norm_num) (by decide) (by decide) [shape86993o0] (by decide +kernel))
private def curve87041a0 : Chart := ⟨87041,25658215,1044236,5086118577437879,3542187672416205,17440764041511620980,873491317224530,608336225105069,407833,1221574565755056591354686,-917782,-2749015278576788412234141,261598,21,12⟩
private def box87041a0 := curve87041a0.asBox
private theorem pass87041a0 : window curve87041a0 box87041a0 qs29 0 13=true := by decide +kernel
private theorem no87041a0 {u v:ℤ} : ¬ Parameters curve87041a0 u v := by
  apply misses (b:=box87041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87041a0
private def shape87041o0 : Shape 87041:=primeShape curve87041a0 (by
  constructor
  · change Nat.Prime 87041;norm_num
  · decide +kernel) no87041a0
theorem viaConic87041 : PowerfulEuclid.Cube.Primitive.SquareGoal 87041:=squareGoal (by decide +kernel) (clearNorm 87041 87041 (by norm_num) (by decide) (by decide) [shape87041o0] (by decide +kernel))
private def curve87089a0 : Chart := ⟨87089,25615735,2088088,3185121777760069559760605135785312389345896236,1884864339113976460528794028071981142167280401,11991435051853304841885874113514135862169198520667,-1451140968144931187828221244486103728659668465,-858743888846610526716152771211629035159821824,438196362082347289063,-2393996377512383273865053471901401573576730280405436165133613885019070,-223521783691814079922,1221165638871163734903617639132305010336034482926439872635255726209453,261490,21,10⟩
private def box87089a0 := curve87089a0.asBox
private theorem pass87089a0 : window curve87089a0 box87089a0 qs29 0 11=true := by decide +kernel
private theorem no87089a0 {u v:ℤ} : ¬ Parameters curve87089a0 u v := by
  apply misses (b:=box87089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87089a0
private def curve87089a1 : Chart := ⟨87089,25615735,2088088,838837366057674234965787709505515154306352927114849434860500311812,496400058747592039627103086230386536030935868329347776340670701337,3158078245040448380600382024000180607739944476632117698703954340747341,159520577179872946630026653820251404818367030158226629289298762855,94399733592809799057318808260973467226025548911295453253936812228,2648252347637874615151125568858,1590454306275223136115137985458072111515603755326523649806145745344757294185901417787712093570254217,22577287843738989097951067410313,13559185440586286440313550102224141044244049777038771799120524949608697714055284043031141591869356909,261490,40,5⟩
private def box87089a1 := curve87089a1.asBox
private theorem pass87089a1 : window curve87089a1 box87089a1 qs29 0 6=true := by decide +kernel
private theorem no87089a1 {u v:ℤ} : ¬ Parameters curve87089a1 u v := by
  apply misses (b:=box87089a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87089a1
private def shape87089o0 : Shape 87089:=doubleShape curve87089a0 curve87089a1 73 1193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no87089a0 no87089a1
private def curve87089a2 : Chart := ⟨87089,20253400,15821687,719964687569578031383785806577556543893969452081,122591132122446482808765104444569737633658240500,2720490370837295548830101149989287261624479643882480,-321823101587642099702393995385403610484673530913,-54798046415260344134776598493270282503323934179,4959577182149867575593,-6031118567137596454692341222120268161069855425592447236024399753298486809,-3231346789414219529893,3929495378888057876567331453417001332416597866997466905214425751068824252,261490,28,6⟩
private def box87089a2 := curve87089a2.asBox
private theorem pass87089a2 : window curve87089a2 box87089a2 qs29 0 7=true := by decide +kernel
private theorem no87089a2 {u v:ℤ} : ¬ Parameters curve87089a2 u v := by
  apply misses (b:=box87089a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87089a2
private def curve87089a3 : Chart := ⟨87089,20253400,15821687,13426714184977250631851381642397992509484550697474104429480514431193793,2286217811844818068931732192368094729476849695310783966787030064301500,50734775306164138956996090229668585630092882157260098355393665430692036940,5817750149769503109010490374137424919597465905506677396972171124944246,990610497402826167509763512899105185060761081444212317502366641479657,491305099877815064990176758115133,10800462053917295166094589530710617581183319927388791336459986225869588511020865031575412626723977150873374,1014410271294231166295119900748367,22299991685292938303433835362335746509247959643803776718771749526292468678628702123855144261731634442495829,261490,38,5⟩
private def box87089a3 := curve87089a3.asBox
private theorem pass87089a3 : window curve87089a3 box87089a3 qs29 0 6=true := by decide +kernel
private theorem no87089a3 {u v:ℤ} : ¬ Parameters curve87089a3 u v := by
  apply misses (b:=box87089a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87089a3
private def shape87089o1 : Shape 87089:=doubleShape curve87089a2 curve87089a3 73 1193 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no87089a2 no87089a3
theorem viaConic87089 : PowerfulEuclid.Cube.Primitive.SquareGoal 87089:=squareGoal (by decide +kernel) (clearNorm 87089 73 (by norm_num) (by decide) (by decide) [shape87089o0,shape87089o1] (by decide +kernel))
private def curve87121a0 : Chart := ⟨87121,21016369,14817780,3228408677,118020375,14403515797924,-117953675,-4312012,243,-127878565967695,-1232,648339066963787,261418,25,6⟩
private def box87121a0 := curve87121a0.asBox
private theorem pass87121a0 : window curve87121a0 box87121a0 qs29 0 7=true := by decide +kernel
private theorem no87121a0 {u v:ℤ} : ¬ Parameters curve87121a0 u v := by
  apply misses (b:=box87121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87121a0
private def shape87121o0 : Shape 87121:=primeShape curve87121a0 (by
  constructor
  · change Nat.Prime 87121;norm_num
  · decide +kernel) no87121a0
theorem viaConic87121 : PowerfulEuclid.Cube.Primitive.SquareGoal 87121:=squareGoal (by decide +kernel) (clearNorm 87121 87121 (by norm_num) (by decide) (by decide) [shape87121o0] (by decide +kernel))
private def curve87281a0 : Chart := ⟨87281,4173104,25445815,2655,16,5220476,-166,-1,0,1,1,-326408,261058,38,7⟩
private def box87281a0 := curve87281a0.asBox
private theorem pass87281a0 : window curve87281a0 box87281a0 qs29 0 8=true := by decide +kernel
private theorem no87281a0 {u v:ℤ} : ¬ Parameters curve87281a0 u v := by
  apply misses (b:=box87281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87281a0
private def shape87281o0 : Shape 87281:=primeShape curve87281a0 (by
  constructor
  · change Nat.Prime 87281;norm_num
  · decide +kernel) no87281a0
theorem viaConic87281 : PowerfulEuclid.Cube.Primitive.SquareGoal 87281:=squareGoal (by decide +kernel) (clearNorm 87281 87281 (by norm_num) (by decide) (by decide) [shape87281o0] (by decide +kernel))
private def ws : Array ℕ:=#[11,3,71,7,3,283,0,3,0,5,3,11,0,3,5,0,3,7,0,3,0,79,3,61,5,3,13,83,3,5,0,3]
private def accepted : List ℕ:=[86897,86929,86993,87041,87089,87121,87281]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5425+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5425 {b : ℕ} (lo : 86801≤b) (hi : b<87313) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5425,by omega⟩
  have eq : 16*(5425+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic86897
  · exact viaConic86929
  · exact viaConic86993
  · exact viaConic87041
  · exact viaConic87089
  · exact viaConic87121
  · exact viaConic87281
#print axioms conicRange5425
end PrimeQuartic191889.AllSmall

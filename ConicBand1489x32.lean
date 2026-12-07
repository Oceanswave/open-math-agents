import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve23857a0 : Chart := ⟨23857,3331872,1573847,8348049,778034,14482282794,2392942,223021,37,153598130759,40,166052033253,690583,36,31⟩
private def box23857a0 := curve23857a0.asBox
private theorem pass23857a0 : window curve23857a0 box23857a0 qs29 0 32=true := by decide +kernel
private theorem no23857a0 {u v:ℤ} : ¬ Parameters curve23857a0 u v := by
  apply misses (b:=box23857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤31 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23857a0
private def shape23857o0 : Shape 23857:=primeShape curve23857a0 (by
  constructor
  · change Nat.Prime 23857;norm_num
  · decide +kernel) no23857a0
theorem viaConic23857 : PowerfulEuclid.Cube.Primitive.SquareGoal 23857:=squareGoal (by decide +kernel) (clearNorm 23857 23857 (by norm_num) (by decide) (by decide) [shape23857o0] (by decide +kernel))
private def curve23873a0 : Chart := ⟨23873,3576584,902081,109965394419651,1041992187500,207458023765619528,3345904556788,31704577851,64346,406171365728458732595,-376673,-2377673621406703387666,690236,51,17⟩
private def box23873a0 := curve23873a0.asBox
private theorem pass23873a0 : window curve23873a0 box23873a0 qs29 0 18=true := by decide +kernel
private theorem no23873a0 {u v:ℤ} : ¬ Parameters curve23873a0 u v := by
  apply misses (b:=box23873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23873a0
private def shape23873o0 : Shape 23873:=primeShape curve23873a0 (by
  constructor
  · change Nat.Prime 23873;norm_num
  · decide +kernel) no23873a0
theorem viaConic23873 : PowerfulEuclid.Cube.Primitive.SquareGoal 23873:=squareGoal (by decide +kernel) (clearNorm 23873 23873 (by norm_num) (by decide) (by decide) [shape23873o0] (by decide +kernel))
private def curve23953a0 : Chart := ⟨23953,3680856,440729,17900649407906551903371516987043019401,10311029233493538499370030934792814500,25008709573037297936591477543635530550716,-4728170991896203195734019827209623403,-2723493891616269846413926402424502899,1925623155525611,-12719995866075497258981439542111050379373502300436507193,84923681592300935,-560976261469562772287855878724451919648293492197754047914,688507,42,38⟩
private def box23953a0 := curve23953a0.asBox
private theorem pass23953a0 : window curve23953a0 box23953a0 qs29 0 39=true := by decide +kernel
private theorem no23953a0 {u v:ℤ} : ¬ Parameters curve23953a0 u v := by
  apply misses (b:=box23953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23953a0
private def curve23953a1 : Chart := ⟨23953,3680856,440729,1330586961494932630775310428050121181501072241508321153,766437057008582118872110479156321774017939986348234500,1858941658268719995771683591068909789929552353618964465348,-116706855109168709840609399847073140836322983525318126,-67224812170188190089812041356553764774084191414992183,18394154810432839426201213,-2999153542097677736701013274837167300845611794450229523824233623223999734163026212,4195339582430728302681490,-684047062701307584331274166471456157397533666267142572385017357758770718300567037,688507,44,39⟩
private def box23953a1 := curve23953a1.asBox
private theorem pass23953a1 : window curve23953a1 box23953a1 qs29 0 40=true := by decide +kernel
private theorem no23953a1 {u v:ℤ} : ¬ Parameters curve23953a1 u v := by
  apply misses (b:=box23953a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23953a1
private def shape23953o0 : Shape 23953:=doubleShape curve23953a0 curve23953a1 17 1409 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no23953a0 no23953a1
private def curve23953a2 : Chart := ⟨23953,3617721,809344,125737029869058707353603039586552329531,286398631700093245619474013241217412,239033179188752444358904283408877316362111,2879662733279553375020977670018660170,6559177256118438655196176888479211,-89450748406134221,-489689277961212058946645438636487502256726597079449100001,-272494595073079345,-1491744718600011015885869434602637923416221206901429245264,688507,31,30⟩
private def box23953a2 := curve23953a2.asBox
private theorem pass23953a2 : window curve23953a2 box23953a2 qs29 0 31=true := by decide +kernel
private theorem no23953a2 {u v:ℤ} : ¬ Parameters curve23953a2 u v := by
  apply misses (b:=box23953a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23953a2
private def curve23953a3 : Chart := ⟨23953,3617721,809344,15785240437443973873569599595329132307796854965804194355,35954970979146366739935287897414647668423455390276076,30008631585710950823162581150308957239614505402767637767767,-757775624505438058614123597939678208965421337397028136,-1726030128953127170581408571422677160571668172595877,-40009114154915221061042509,57636096160144553855856777553274544036721519608132946067704497607803052722761870049,40666130652313493022140067,-58582577151356302630200252719965902498171776554764164395323420046301974412517498698,688507,65,13⟩
private def box23953a3 := curve23953a3.asBox
private theorem pass23953a3 : window curve23953a3 box23953a3 qs29 0 14=true := by decide +kernel
private theorem no23953a3 {u v:ℤ} : ¬ Parameters curve23953a3 u v := by
  apply misses (b:=box23953a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23953a3
private def shape23953o1 : Shape 23953:=doubleShape curve23953a2 curve23953a3 17 1409 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no23953a2 no23953a3
theorem viaConic23953 : PowerfulEuclid.Cube.Primitive.SquareGoal 23953:=squareGoal (by decide +kernel) (clearNorm 23953 17 (by norm_num) (by decide) (by decide) [shape23953o0,shape23953o1] (by decide +kernel))
private def curve24001a0 : Chart := ⟨24001,3716324,121095,51247043991,323757250,98770559458412,-21834612364,-137941889,-1337,56264645574385083,-8643,363721265294996464,687474,55,13⟩
private def box24001a0 := curve24001a0.asBox
private theorem pass24001a0 : window curve24001a0 box24001a0 qs29 0 14=true := by decide +kernel
private theorem no24001a0 {u v:ℤ} : ¬ Parameters curve24001a0 u v := by
  apply misses (b:=box24001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24001a0
private def shape24001o0 : Shape 24001:=primeShape curve24001a0 (by
  constructor
  · change Nat.Prime 24001;norm_num
  · decide +kernel) no24001a0
theorem viaConic24001 : PowerfulEuclid.Cube.Primitive.SquareGoal 24001:=squareGoal (by decide +kernel) (clearNorm 24001 24001 (by norm_num) (by decide) (by decide) [shape24001o0] (by decide +kernel))
private def curve24049a0 : Chart := ⟨24049,3464820,1379807,7760834897,709253910,13847565487140,-3435022301,-313922797,-1073,6576491546006709,1307,-8010693803010968,686444,39,27⟩
private def box24049a0 := curve24049a0.asBox
private theorem pass24049a0 : window curve24049a0 box24049a0 qs29 0 28=true := by decide +kernel
private theorem no24049a0 {u v:ℤ} : ¬ Parameters curve24049a0 u v := by
  apply misses (b:=box24049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24049a0
private def shape24049o0 : Shape 24049:=primeShape curve24049a0 (by
  constructor
  · change Nat.Prime 24049;norm_num
  · decide +kernel) no24049a0
theorem viaConic24049 : PowerfulEuclid.Cube.Primitive.SquareGoal 24049:=squareGoal (by decide +kernel) (clearNorm 24049 24049 (by norm_num) (by decide) (by decide) [shape24049o0] (by decide +kernel))
private def curve24097a0 : Chart := ⟨24097,2415852,2855863,151,4,227146,-38,-1,0,1,1,-57175,685419,145,8⟩
private def box24097a0 := curve24097a0.asBox
private theorem pass24097a0 : window curve24097a0 box24097a0 qs29 0 9=true := by decide +kernel
private theorem no24097a0 {u v:ℤ} : ¬ Parameters curve24097a0 u v := by
  apply misses (b:=box24097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24097a0
private def shape24097o0 : Shape 24097:=primeShape curve24097a0 (by
  constructor
  · change Nat.Prime 24097;norm_num
  · decide +kernel) no24097a0
theorem viaConic24097 : PowerfulEuclid.Cube.Primitive.SquareGoal 24097:=squareGoal (by decide +kernel) (clearNorm 24097 24097 (by norm_num) (by decide) (by decide) [shape24097o0] (by decide +kernel))
private def curve24113a0 : Chart := ⟨24113,2984641,2260996,13815614786739940115,2868064448782780016,19129852584853885086707,6512482513772270414,1351964415582641275,8561891,77207176897210201522099966799,-92775457,-836606203036048750360746243962,685077,49,29⟩
private def box24113a0 := curve24113a0.asBox
private theorem pass24113a0 : window curve24113a0 box24113a0 qs29 0 30=true := by decide +kernel
private theorem no24113a0 {u v:ℤ} : ¬ Parameters curve24113a0 u v := by
  apply misses (b:=box24113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24113a0
private def shape24113o0 : Shape 24113:=primeShape curve24113a0 (by
  constructor
  · change Nat.Prime 24113;norm_num
  · decide +kernel) no24113a0
theorem viaConic24113 : PowerfulEuclid.Cube.Primitive.SquareGoal 24113:=squareGoal (by decide +kernel) (clearNorm 24113 24113 (by norm_num) (by decide) (by decide) [shape24113o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,0,0,3,5,19,3,0,11,3,0,7,3,0,5,3,0,0,3,5,37,3,13,43,3,7,127,3,107,5,3]
private def accepted : List ℕ:=[23857,23873,23953,24001,24049,24097,24113]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1489+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1489 {b : ℕ} (lo : 23825≤b) (hi : b<24337) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1489,by omega⟩
  have eq : 16*(1489+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic23857
  · exact viaConic23873
  · exact viaConic23953
  · exact viaConic24001
  · exact viaConic24049
  · exact viaConic24097
  · exact viaConic24113
#print axioms conicRange1489
end PrimeQuartic191889.AllSmall

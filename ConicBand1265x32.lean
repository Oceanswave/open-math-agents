import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve20353a0 : Chart := ⟨20353,2846529,573056,4410862019603,128067785125,7395073466690756,-226833707128,-6586034733,-27239,10358998510755662542,-35769,13602959643570589723,777959,56,19⟩
private def box20353a0 := curve20353a0.asBox
private theorem pass20353a0 : window curve20353a0 box20353a0 qs29 0 20=true := by decide +kernel
private theorem no20353a0 {u v:ℤ} : ¬ Parameters curve20353a0 u v := by
  apply misses (b:=box20353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20353a0
private def shape20353o0 : Shape 20353:=primeShape curve20353a0 (by
  constructor
  · change Nat.Prime 20353;norm_num
  · decide +kernel) no20353a0
theorem viaConic20353 : PowerfulEuclid.Cube.Primitive.SquareGoal 20353:=squareGoal (by decide +kernel) (clearNorm 20353 20353 (by norm_num) (by decide) (by decide) [shape20353o0] (by decide +kernel))
private def curve20369a0 : Chart := ⟨20369,2188280,1913753,185278748787,997438,274078526041042,-21678868195,-116707,3197,-102524731839105822,-13886,445310737040295103,777501,67,22⟩
private def box20369a0 := curve20369a0.asBox
private theorem pass20369a0 : window curve20369a0 box20369a0 qs29 0 23=true := by decide +kernel
private theorem no20369a0 {u v:ℤ} : ¬ Parameters curve20369a0 u v := by
  apply misses (b:=box20369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20369a0
private def shape20369o0 : Shape 20369:=primeShape curve20369a0 (by
  constructor
  · change Nat.Prime 20369;norm_num
  · decide +kernel) no20369a0
theorem viaConic20369 : PowerfulEuclid.Cube.Primitive.SquareGoal 20369:=squareGoal (by decide +kernel) (clearNorm 20369 20369 (by norm_num) (by decide) (by decide) [shape20369o0] (by decide +kernel))
private def shape20417o0 : Shape 20417:=badShape 20417 17 31372 2917177 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve20417a0 : Chart := ⟨20417,2899172,325127,15200315137760232917100276382409103866,4134952715586379217446660328036287549,24070994327496032743670769986350643609668,2310184905172237899208175734264233191,628441269840420501343171714289059710,-23394532824192458,-85585966103304049948323953269496774149414320522680701173,-95015633854404271,-347602787346008758083708209331570802466201051256707290598,776129,40,32⟩
private def box20417a0 := curve20417a0.asBox
private theorem pass20417a0 : window curve20417a0 box20417a0 qs29 0 33=true := by decide +kernel
private theorem no20417a0 {u v:ℤ} : ¬ Parameters curve20417a0 u v := by
  apply misses (b:=box20417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20417a0
private def curve20417a1 : Chart := ⟨20417,2899172,325127,1064542541191786565977533596241564053421135652075855333,289588276941993060513157299129212892589705258868472848,1685793829895218254319613768145070860111737531172970632022,-5552470730158975130764744794906544672497561542931724,-1510442626104413338039218840721937258214778608712147,2945939652681387460678901,-25903089286708847105862427302173002752867078857690582970012493207870342849211155,62069632911384463933728665,-545766523707782765227874132267011791604030153570621305092629601616070581325421676,776129,101,12⟩
private def box20417a1 := curve20417a1.asBox
private theorem pass20417a1 : window curve20417a1 box20417a1 qs29 0 13=true := by decide +kernel
private theorem no20417a1 {u v:ℤ} : ¬ Parameters curve20417a1 u v := by
  apply misses (b:=box20417a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20417a1
private def shape20417o1 : Shape 20417:=doubleShape curve20417a0 curve20417a1 17 1201 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no20417a0 no20417a1
theorem viaConic20417 : PowerfulEuclid.Cube.Primitive.SquareGoal 20417:=squareGoal (by decide +kernel) (clearNorm 20417 17 (by norm_num) (by decide) (by decide) [shape20417o0,shape20417o1] (by decide +kernel))
private def curve20513a0 : Chart := ⟨20513,2896751,490264,156346073943805180187029250783389047,12748110910229170718026819823610745,261502171113202841340812607525679188292,-18067950182967165386890956925102891,-1473220446429299017057384885223102,8007030060905681,-241973976950026063871594514172306288747274626541606592,-4190636128515246,126641823779115112242683387576990388445105550856079951,773404,37,30⟩
private def box20513a0 := curve20513a0.asBox
private theorem pass20513a0 : window curve20513a0 box20513a0 qs29 0 31=true := by decide +kernel
private theorem no20513a0 {u v:ℤ} : ¬ Parameters curve20513a0 u v := by
  apply misses (b:=box20513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20513a0
private def curve20513a1 : Chart := ⟨20513,2896751,490264,6724165965931619202203177760504768336987142941587160771232,548273527759287877880746142175769290195526128097977081085,11246742272841682021234727537972507606140666339678807332031867,1157280052623002565307398658953296499714475607821791933451,94362039882987695525584741372520846785842462967076110523,835481373263837510334704768,1617199350853843555735618450753567076653817446267172068417282082876593501327096151743345,-2242939616126657951722158063,-4341545613439951232373817191515580997133501923555423785503210206363112053672103328809027,773404,41,27⟩
private def box20513a1 := curve20513a1.asBox
private theorem pass20513a1 : window curve20513a1 box20513a1 qs29 0 28=true := by decide +kernel
private theorem no20513a1 {u v:ℤ} : ¬ Parameters curve20513a1 u v := by
  apply misses (b:=box20513a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20513a1
private def shape20513o0 : Shape 20513:=doubleShape curve20513a0 curve20513a1 73 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no20513a0 no20513a1
private def shape20513o1 : Shape 20513:=badShape 20513 73 1182319 2689544 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic20513 : PowerfulEuclid.Cube.Primitive.SquareGoal 20513:=squareGoal (by decide +kernel) (clearNorm 20513 73 (by norm_num) (by decide) (by decide) [shape20513o0,shape20513o1] (by decide +kernel))
private def curve20593a0 : Chart := ⟨20593,2862431,734436,2626642926313,2679015229,4442778310462668,395554305492,403441213,-683,-456962356320719153,-49338,-33009676041217630411,771149,43,26⟩
private def box20593a0 := curve20593a0.asBox
private theorem pass20593a0 : window curve20593a0 box20593a0 qs29 0 27=true := by decide +kernel
private theorem no20593a0 {u v:ℤ} : ¬ Parameters curve20593a0 u v := by
  apply misses (b:=box20593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20593a0
private def shape20593o0 : Shape 20593:=primeShape curve20593a0 (by
  constructor
  · change Nat.Prime 20593;norm_num
  · decide +kernel) no20593a0
theorem viaConic20593 : PowerfulEuclid.Cube.Primitive.SquareGoal 20593:=squareGoal (by decide +kernel) (clearNorm 20593 20593 (by norm_num) (by decide) (by decide) [shape20593o0] (by decide +kernel))
private def curve20641a0 : Chart := ⟨20641,2919761,518760,476676949,1682384,813996594045,56811060,200509,-314,-30462179814873,-311,-30171139880336,769804,35,30⟩
private def box20641a0 := curve20641a0.asBox
private theorem pass20641a0 : window curve20641a0 box20641a0 qs29 0 31=true := by decide +kernel
private theorem no20641a0 {u v:ℤ} : ¬ Parameters curve20641a0 u v := by
  apply misses (b:=box20641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20641a0
private def shape20641o0 : Shape 20641:=primeShape curve20641a0 (by
  constructor
  · change Nat.Prime 20641;norm_num
  · decide +kernel) no20641a0
theorem viaConic20641 : PowerfulEuclid.Cube.Primitive.SquareGoal 20641:=squareGoal (by decide +kernel) (clearNorm 20641 20641 (by norm_num) (by decide) (by decide) [shape20641o0] (by decide +kernel))
private def shape20689o0 : Shape 20689:=badShape 20689 17 1664388 2466865 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve20689a0 : Chart := ⟨20689,1904463,2286620,38491002460611356859006396259533701217473,12749902489219438152291747948931445477157,16359525923460119482372846348487224341159480,8360684825861935742801088257620011824420,2769424266928878858991731381679729395317,822794268323551770,2923779400839625217146914389338666139205562321928189597201821,2999521838621009311,10658727827549784718781101953247705869426001492232680019940229,768464,109,45⟩
private def box20689a0 := curve20689a0.asBox
private theorem pass20689a0 : window curve20689a0 box20689a0 qs29 0 46=true := by decide +kernel
private theorem no20689a0 {u v:ℤ} : ¬ Parameters curve20689a0 u v := by
  apply misses (b:=box20689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤45 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20689a0
private def curve20689a1 : Chart := ⟨20689,1904463,2286620,1375517458465867786117426439754390214721042517537036403,455631506208993575335174765017360750240688597675681521,584625298461787994191777847468741671324182195363862004508,-300414032866537756491622032927309476792297321127758656,-99510258803956288165703666628529053316427470238641925,-13304389245430712874600511,1698738992707592741940141239065697266763320428956021225582525927575400543436123527,1173323675194414697098414,-149813015941657707290286148640432652636640793967645208786598870740038654103953789,768464,74,66⟩
private def box20689a1 := curve20689a1.asBox
private theorem pass20689a1 : window curve20689a1 box20689a1 qs29 0 67=true := by decide +kernel
private theorem no20689a1 {u v:ℤ} : ¬ Parameters curve20689a1 u v := by
  apply misses (b:=box20689a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤66 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20689a1
private def shape20689o1 : Shape 20689:=doubleShape curve20689a0 curve20689a1 17 1217 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no20689a0 no20689a1
theorem viaConic20689 : PowerfulEuclid.Cube.Primitive.SquareGoal 20689:=squareGoal (by decide +kernel) (clearNorm 20689 17 (by norm_num) (by decide) (by decide) [shape20689o0,shape20689o1] (by decide +kernel))
private def curve20737a0 : Chart := ⟨20737,2985552,62207,2723522692882278094468062738628906799,56696204533752461051265196325514406,4702844917165728759244194228417143324542,-200252024995067689273039842754018201,-4168692920051690698571209164082395,5402915413272747,-1868248938297918458421581237091784275943983358483246466,-12833492028892816,4437633393025961069991519934200557286404587596229247331,767129,223,4⟩
private def box20737a0 := curve20737a0.asBox
private theorem pass20737a0 : window curve20737a0 box20737a0 qs29 0 5=true := by decide +kernel
private theorem no20737a0 {u v:ℤ} : ¬ Parameters curve20737a0 u v := by
  apply misses (b:=box20737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20737a0
private def curve20737a1 : Chart := ⟨20737,2985552,62207,2379847780709142394292998687038791399114715099891126132847,49541844056194683195360113913185449713849791369360429864,4109403996664219143612874617044555482641716129233143958135408,611683097314052444551048019648795913842928464931425035650,12733549122168243707143563264166297876254457209580529983,400293738323257364091216572,422799958165824560399818879213675509602280775974885105808841470130564381436863926374389,-1811848638717410651651844455,-1913718490479868077697316497976448868644802833779525739092006282877559844873875349563243,767129,52,18⟩
private def box20737a1 := curve20737a1.asBox
private theorem pass20737a1 : window curve20737a1 box20737a1 qs29 0 19=true := by decide +kernel
private theorem no20737a1 {u v:ℤ} : ¬ Parameters curve20737a1 u v := by
  apply misses (b:=box20737a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20737a1
private def shape20737o0 : Shape 20737:=doubleShape curve20737a0 curve20737a1 89 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no20737a0 no20737a1
private def curve20737a2 : Chart := ⟨20737,561537,2932928,84175038398372040582623696220525700889,5820893062510059353272353515312926816,32948328020667401828741531724157573345319,26186158135900921013776118542806082873,1810831680357213589572957052606333321,47136764615579795,483149588566129354991336954343319995567987741885817289744,-93731725573641351,-960745715490408148254093056881260184331231611411957357931,767129,68,63⟩
private def box20737a2 := curve20737a2.asBox
private theorem pass20737a2 : window curve20737a2 box20737a2 qs29 0 64=true := by decide +kernel
private theorem no20737a2 {u v:ℤ} : ¬ Parameters curve20737a2 u v := by
  apply misses (b:=box20737a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤63 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20737a2
private def curve20737a3 : Chart := ⟨20737,561537,2932928,1357912192495173669966693434226901578933091276625576340917233,93902679597065002643968430112970544479736072522886033976352,531522612794673703219940776795353161958610013611506704235805007,379907454924722192495123960737476415685343849369232324536382,26271454232089014469702080894685293974488850962292476113105,9418056475892078741062174209,1400519512741335649474222539809811341772285193096631819489431485605135015513795331968606842,-4700955077483623736551099721,-699059230679826286621293341493026878882520728446443739310412347893297907192752240098346187,767129,77,61⟩
private def box20737a3 := curve20737a3.asBox
private theorem pass20737a3 : window curve20737a3 box20737a3 qs29 0 62=true := by decide +kernel
private theorem no20737a3 {u v:ℤ} : ¬ Parameters curve20737a3 u v := by
  apply misses (b:=box20737a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤61 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20737a3
private def shape20737o1 : Shape 20737:=doubleShape curve20737a2 curve20737a3 89 233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no20737a2 no20737a3
theorem viaConic20737 : PowerfulEuclid.Cube.Primitive.SquareGoal 20737:=squareGoal (by decide +kernel) (clearNorm 20737 89 (by norm_num) (by decide) (by decide) [shape20737o0,shape20737o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,47,11,3,5,7,3,0,0,3,23,0,3,11,5,3,103,0,3,5,29,3,0,37,3,0,7,3,0,5,3,0]
private def accepted : List ℕ:=[20353,20369,20417,20513,20593,20641,20689,20737]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1265+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1265 {b : ℕ} (lo : 20241≤b) (hi : b<20753) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1265,by omega⟩
  have eq : 16*(1265+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic20353
  · exact viaConic20369
  · exact viaConic20417
  · exact viaConic20513
  · exact viaConic20593
  · exact viaConic20641
  · exact viaConic20689
  · exact viaConic20737
#print axioms conicRange1265
end PrimeQuartic191889.AllSmall

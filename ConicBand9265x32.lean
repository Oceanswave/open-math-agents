import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve148289a0 : Chart := ⟨148289,56992705,3556888,1207255457994545055256627163406862368567102121,735598866655564472957598438167992282475319780,6775574384908336478056803830824765287433368750655,-171519033854367129599015336496168752406261127,-104509121145509823151839170364294057989984579,-107328439898561875637,103317545052776884268871340621722103612471795007135651321405289652295,-478643195988487030066,460756161297824374995803419003807715832200026619266065273807283161737,175427,14,7⟩
private def box148289a0 := curve148289a0.asBox
private theorem pass148289a0 : window curve148289a0 box148289a0 qs29 0 8=true := by decide +kernel
private theorem no148289a0 {u v:ℤ} : ¬ Parameters curve148289a0 u v := by
  apply misses (b:=box148289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148289a0
private def curve148289a1 : Chart := ⟨148289,56992705,3556888,703783091881549938406204668924812089431370749319917815492522227339477,428825598866546065956029631490418587813932697357694453069892965445288,3949896981874540803289516377895921598089696811288256554210997184418828843,284523087287936113688295468519116616713168739399605845639051046998278,173364186643663730823622219459327112933434384809507266909780416028845,-192825860372350349401290856379231,-307914208976450170478994514993298553333704619585238984178367560585133450882899769486233050372007429370385,-169751352845401832403438538759856,-271067653649474471647195920604614833809805904233363644537223027576258407975603537400055599066411846536431,175427,10,9⟩
private def box148289a1 := curve148289a1.asBox
private theorem pass148289a1 : window curve148289a1 box148289a1 qs29 0 10=true := by decide +kernel
private theorem no148289a1 {u v:ℤ} : ¬ Parameters curve148289a1 u v := by
  apply misses (b:=box148289a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148289a1
private def shape148289o0 : Shape 148289:=doubleShape curve148289a0 curve148289a1 257 577 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no148289a0 no148289a1
private def shape148289o1 : Shape 148289:=badShape 148289 257 17538680 54343487 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic148289 : PowerfulEuclid.Cube.Primitive.SquareGoal 148289:=squareGoal (by decide +kernel) (clearNorm 148289 257 (by norm_num) (by decide) (by decide) [shape148289o0,shape148289o1] (by decide +kernel))
private def curve148417a0 : Chart := ⟨148417,55863432,12188033,116739413344512711222490641200592124811682893196893,34193208965501465814171253060103275214402397913332,773754438629684834383736432688543567375432002795123472,-54803608038326892637172406315944865885198739603834,-16052087020411857687385984009376254201407166537459,-32334101594660129574447,11745069660674878043030659227947685370369850956252832567904294001068457185634,11677889340035945795548,-4241887574542225456019665938331217544231169207681193722307670469659164452473,175313,31,2⟩
private def box148417a0 := curve148417a0.asBox
private theorem pass148417a0 : window curve148417a0 box148417a0 qs29 0 3=true := by decide +kernel
private theorem no148417a0 {u v:ℤ} : ¬ Parameters curve148417a0 u v := by
  apply misses (b:=box148417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148417a0
private def curve148417a1 : Chart := ⟨148417,55863432,12188033,12021045400342934209102321845736856042829066523697847430329395584297395941,3520988375576986151637873041633583121118602085434697468250657924387975156,79676066283071720929122174872902945363669457741774982008039446166837591638152,1154126548238434140221141763720523575213839019265910109729206239481562407,338045987263003834775526631940984867409897885136078399121308064221544873,31043568326604146482362056823391193,237471072564555960601711310255929316005063048695313991437232027493938646333016772173027228855551664360637043421,-7628398212204972946270636570740445,-58354242216716796761565343914698607133651788509257231459077158620144345848522656780132350019653200974446997722,175313,10,7⟩
private def box148417a1 := curve148417a1.asBox
private theorem pass148417a1 : window curve148417a1 box148417a1 qs29 0 8=true := by decide +kernel
private theorem no148417a1 {u v:ℤ} : ¬ Parameters curve148417a1 u v := by
  apply misses (b:=box148417a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148417a1
private def shape148417o0 : Shape 148417:=doubleShape curve148417a0 curve148417a1 193 769 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no148417a0 no148417a1
private def curve148417a2 : Chart := ⟨148417,55516032,13683617,61225268992810226606923099813323274782558197821,40456011210285175532913454597429892787234983616,222383703396203343359607121293836226460759999044864,-25291546145250227400815081997141878242811352590,-16711973523511073846286353024478517510426014059,-1383358412752399860857,127081505703824442230429849466315182719101915901701494629675557360382530,-1840806907532541874740,169104775279308991887698938084295661560343777068014104861559525284372593,175313,15,11⟩
private def box148417a2 := curve148417a2.asBox
private theorem pass148417a2 : window curve148417a2 box148417a2 qs29 0 12=true := by decide +kernel
private theorem no148417a2 {u v:ℤ} : ¬ Parameters curve148417a2 u v := by
  apply misses (b:=box148417a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148417a2
private def curve148417a3 : Chart := ⟨148417,55516032,13683617,9935331136691446826082495232620954089152241282616388827316603945228021,6564999622804195173125795729505683618798806343736514074254488646897856,36087317687481523733119574120239987166898283617022076222831110159270555776,-736232998585812058034049040465534480461513449542346740303998977567045,-486482965843191058452482108370184361972116699720065732963632129488739,-651510192831628581543004136768288,1742243087404206009374406198030837216753346938053869103677002664485683785849548846537116980993991684729849,379811732077560917641474467807529,-1015677685488122414870093940905802351769994979680437509356221286466708237897326999470189317063907459322615,175313,15,10⟩
private def box148417a3 := curve148417a3.asBox
private theorem pass148417a3 : window curve148417a3 box148417a3 qs29 0 11=true := by decide +kernel
private theorem no148417a3 {u v:ℤ} : ¬ Parameters curve148417a3 u v := by
  apply misses (b:=box148417a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148417a3
private def shape148417o1 : Shape 148417:=doubleShape curve148417a2 curve148417a3 193 769 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no148417a2 no148417a3
theorem viaConic148417 : PowerfulEuclid.Cube.Primitive.SquareGoal 148417:=squareGoal (by decide +kernel) (clearNorm 148417 193 (by norm_num) (by decide) (by decide) [shape148417o0,shape148417o1] (by decide +kernel))
private def curve148513a0 : Chart := ⟨148513,40246479,40692016,117393721952017,3054042984375,724634115310958916,-36811869597513,-957674995022,-9479,2153893881511064967740,236373,-53710555802765582827261,175228,19,4⟩
private def box148513a0 := curve148513a0.asBox
private theorem pass148513a0 : window curve148513a0 box148513a0 qs29 0 5=true := by decide +kernel
private theorem no148513a0 {u v:ℤ} : ¬ Parameters curve148513a0 u v := by
  apply misses (b:=box148513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148513a0
private def shape148513o0 : Shape 148513:=primeShape curve148513a0 (by
  constructor
  · change Nat.Prime 148513;norm_num
  · decide +kernel) no148513a0
theorem viaConic148513 : PowerfulEuclid.Cube.Primitive.SquareGoal 148513:=squareGoal (by decide +kernel) (clearNorm 148513 148513 (by norm_num) (by decide) (by decide) [shape148513o0] (by decide +kernel))
private def shape148529o0 : Shape 148529:=badShape 148529 17 28758665 49493608 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape148529o1 : Shape 148529:=badShape 148529 17 33598960 46344233 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic148529 : PowerfulEuclid.Cube.Primitive.SquareGoal 148529:=squareGoal (by decide +kernel) (clearNorm 148529 17 (by norm_num) (by decide) (by decide) [shape148529o0,shape148529o1] (by decide +kernel))
private def curve148609a0 : Chart := ⟨148609,56328452,10444185,6049465658424431341,629011054661017754,44267678215488457918740,467364899473095817,48595645455019959,-7909055,-27048950355059483520984945342,31787598,108713513840602717802909956573,175143,9,6⟩
private def box148609a0 := curve148609a0.asBox
private theorem pass148609a0 : window curve148609a0 box148609a0 qs29 0 7=true := by decide +kernel
private theorem no148609a0 {u v:ℤ} : ¬ Parameters curve148609a0 u v := by
  apply misses (b:=box148609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148609a0
private def shape148609o0 : Shape 148609:=primeShape curve148609a0 (by
  constructor
  · change Nat.Prime 148609;norm_num
  · decide +kernel) no148609a0
theorem viaConic148609 : PowerfulEuclid.Cube.Primitive.SquareGoal 148609:=squareGoal (by decide +kernel) (clearNorm 148609 148609 (by norm_num) (by decide) (by decide) [shape148609o0] (by decide +kernel))
private def curve148721a0 : Chart := ⟨148721,52717444,22589215,244576655582413476575,73110617716053618,1775564771729199282977588,-60327447298093618782,-18033515613717637,-63384254,27759896972065806017879629363775,258048495,-113015444419313324786875009185719,175044,14,4⟩
private def box148721a0 := curve148721a0.asBox
private theorem pass148721a0 : window curve148721a0 box148721a0 qs29 0 5=true := by decide +kernel
private theorem no148721a0 {u v:ℤ} : ¬ Parameters curve148721a0 u v := by
  apply misses (b:=box148721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148721a0
private def shape148721o0 : Shape 148721:=primeShape curve148721a0 (by
  constructor
  · change Nat.Prime 148721;norm_num
  · decide +kernel) no148721a0
theorem viaConic148721 : PowerfulEuclid.Cube.Primitive.SquareGoal 148721:=squareGoal (by decide +kernel) (clearNorm 148721 148721 (by norm_num) (by decide) (by decide) [shape148721o0] (by decide +kernel))
private def ws : Array ℕ:=#[53,3,31,0,3,83,7,3,13,5,3,0,151,3,5,37,3,0,0,3,7,11,3,0,5,3,61,7,3,5,0,3]
private def accepted : List ℕ:=[148289,148417,148513,148529,148609,148721]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9265+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9265 {b : ℕ} (lo : 148241≤b) (hi : b<148753) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9265,by omega⟩
  have eq : 16*(9265+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic148289
  · exact viaConic148417
  · exact viaConic148513
  · exact viaConic148529
  · exact viaConic148609
  · exact viaConic148721
#print axioms conicRange9265
end PrimeQuartic191889.AllSmall

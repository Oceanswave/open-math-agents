import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve64817a0 : Chart := ⟨64817,16442327,1400672,2016,121,8117989,983,59,0,1,1,3958325,326333,19,9⟩
private def box64817a0 := curve64817a0.asBox
private theorem pass64817a0 : window curve64817a0 box64817a0 qs29 0 10=true := by decide +kernel
private theorem no64817a0 {u v:ℤ} : ¬ Parameters curve64817a0 u v := by
  apply misses (b:=box64817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass64817a0
private def shape64817o0 : Shape 64817:=primeShape curve64817a0 (by
  constructor
  · change Nat.Prime 64817;norm_num
  · decide +kernel) no64817a0
theorem viaConic64817 : PowerfulEuclid.Cube.Primitive.SquareGoal 64817:=squareGoal (by decide +kernel) (clearNorm 64817 64817 (by norm_num) (by decide) (by decide) [shape64817o0] (by decide +kernel))
private def curve64849a0 : Chart := ⟨64849,15796935,4813768,1005190340347960027288992,500312537315743670000623,2676825246641317446081893157,256644013799846212256465,127739207767008239697413,11976856968,8185509467647739460934196975824051909,-2347437229,-1604341582606121565255827567153475620,326212,20,18⟩
private def box64849a0 := curve64849a0.asBox
private theorem pass64849a0 : window curve64849a0 box64849a0 qs29 0 19=true := by decide +kernel
private theorem no64849a0 {u v:ℤ} : ¬ Parameters curve64849a0 u v := by
  apply misses (b:=box64849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass64849a0
private def shape64849o0 : Shape 64849:=primeShape curve64849a0 (by
  constructor
  · change Nat.Prime 64849;norm_num
  · decide +kernel) no64849a0
theorem viaConic64849 : PowerfulEuclid.Cube.Primitive.SquareGoal 64849:=squareGoal (by decide +kernel) (clearNorm 64849 64849 (by norm_num) (by decide) (by decide) [shape64849o0] (by decide +kernel))
private def curve65041a0 : Chart := ⟨65041,16584111,335060,52490885327418032549385574343719780884667,49362692149585266085053803175478767211185,59562140367136808224803663719166607295176452,16960637238753685521246634164859802170174,15949868428682723414557442434719673846573,747993800935675609,14395493639601792700756669084574720307924978227930165789343723,20417388553538433,392942276649986209226918131801431183957637771746395236688762,325490,84,13⟩
private def box65041a0 := curve65041a0.asBox
private theorem pass65041a0 : window curve65041a0 box65041a0 qs29 0 14=true := by decide +kernel
private theorem no65041a0 {u v:ℤ} : ¬ Parameters curve65041a0 u v := by
  apply misses (b:=box65041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65041a0
private def curve65041a1 : Chart := ⟨65041,16584111,335060,161578140729176440337419941757522971050816153624172789991805853781,151948894920820880712392692044137704436704237252313744612895206025,183344971957354930815368364841750466369648919648129621977836842486036,59853248750186680295186210478685919400754216211962176268539227249,56286295683124145791194297740411942640205774808727347837749107346,1046639952275925732375972495906,71083930703484060147319377954350088540386586442510669933518716077226011085723199933769248233068697,4945044924265565429915475036121,335849238276965361173486715928953507913759844467800725155839030537431862164791656688275136830787273,325490,58,19⟩
private def box65041a1 := curve65041a1.asBox
private theorem pass65041a1 : window curve65041a1 box65041a1 qs29 0 20=true := by decide +kernel
private theorem no65041a1 {u v:ℤ} : ¬ Parameters curve65041a1 u v := by
  apply misses (b:=box65041a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65041a1
private def shape65041o0 : Shape 65041:=doubleShape curve65041a0 curve65041a1 193 337 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no65041a0 no65041a1
private def curve65041a2 : Chart := ⟨65041,16569135,780236,1534030187247483502994640734530522813051783,513142617663146912224790145727818591603165,5779275037449769985652493894067064974117677140,-764460806397275354385467743322184391050609,-255716883902684458774002855284046934979348,6907980161365980893,-19895083358321414684188081947620526643001443434082359150699097933,-6896105235765667315,19860883399842468052284729428414413083839098619187579904026751758,325490,40,5⟩
private def box65041a2 := curve65041a2.asBox
private theorem pass65041a2 : window curve65041a2 box65041a2 qs29 0 6=true := by decide +kernel
private theorem no65041a2 {u v:ℤ} : ¬ Parameters curve65041a2 u v := by
  apply misses (b:=box65041a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65041a2
private def curve65041a3 : Chart := ⟨65041,16569135,780236,431417161823680463883862869145732796244009145222816278517097036281,144311717959233398560784313502631743011722605942671045339392659317,1625312496965085062849154637468366336145302515423923048086709745980124,178701853115541162096717056383570719748376709940004182538956105247,59776878871921562389423252778142113315732843646957605858026492300,-1241284895189537280458025809351,-835679952841613438704920689328282451848256205610941942825224813896875312471848353624913960509919028,-11557048168370631003055367678894,-7780642063526844212637932209700209296993316741953116353629629798503076345098364449270968362808477681,325490,17,13⟩
private def box65041a3 := curve65041a3.asBox
private theorem pass65041a3 : window curve65041a3 box65041a3 qs29 0 14=true := by decide +kernel
private theorem no65041a3 {u v:ℤ} : ¬ Parameters curve65041a3 u v := by
  apply misses (b:=box65041a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65041a3
private def shape65041o1 : Shape 65041:=doubleShape curve65041a2 curve65041a3 193 337 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no65041a2 no65041a3
theorem viaConic65041 : PowerfulEuclid.Cube.Primitive.SquareGoal 65041:=squareGoal (by decide +kernel) (clearNorm 65041 193 (by norm_num) (by decide) (by decide) [shape65041o0,shape65041o1] (by decide +kernel))
private def curve65089a0 : Chart := ⟨65089,16532415,1560088,6280579865202574417,1212225041361314673,24578096180804477760828,2724608429421637464,525881150616098569,-19325551,-206055626568640475754415286752,-32521534,-346755705197918784619563623217,325310,17,12⟩
private def box65089a0 := curve65089a0.asBox
private theorem pass65089a0 : window curve65089a0 box65089a0 qs29 0 13=true := by decide +kernel
private theorem no65089a0 {u v:ℤ} : ¬ Parameters curve65089a0 u v := by
  apply misses (b:=box65089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65089a0
private def shape65089o0 : Shape 65089:=primeShape curve65089a0 (by
  constructor
  · change Nat.Prime 65089;norm_num
  · decide +kernel) no65089a0
theorem viaConic65089 : PowerfulEuclid.Cube.Primitive.SquareGoal 65089:=squareGoal (by decide +kernel) (clearNorm 65089 65089 (by norm_num) (by decide) (by decide) [shape65089o0] (by decide +kernel))
private def shape65201o0 : Shape 65201:=badShape 65201 113 7402601 14912480 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve65201a0 : Chart := ⟨65201,12619024,10860055,6629387243998338375553745038786726414837,781512337897869279058277841511327899648,20841129435292927182257608453376273067002740,593247778211721283762681554867344511401,69935642773423591992779595194152221277,-47659667168475083,-88886332644152304190281478518224255970258309986080748541893,-1133335367807885735,-2113695509963370196758983946609767207504594143874738815793932,324891,17,17⟩
private def box65201a0 := curve65201a0.asBox
private theorem pass65201a0 : window curve65201a0 box65201a0 qs29 0 18=true := by decide +kernel
private theorem no65201a0 {u v:ℤ} : ¬ Parameters curve65201a0 u v := by
  apply misses (b:=box65201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65201a0
private def curve65201a1 : Chart := ⟨65201,12619024,10860055,72013475951600896309591477798973796366932044262106484719272909,8489384897833201969893778834170083291245859811155276429205504,226392292100812010418782770254286372003063888874976087354953803220,22365932468340739357139332822205082763212860398160350121709854,2636631641698558621992159654372925684890836345574805400625413,30286417852364929928673637846,2129525189858274446633639904234657737580354265573550991402323848123802535162748263153360228793,106636133374661390993530141589,7497893388296367388122872007296944577845896428923332610901325218723633426039424908277307157506,324891,18,16⟩
private def box65201a1 := curve65201a1.asBox
private theorem pass65201a1 : window curve65201a1 box65201a1 qs29 0 17=true := by decide +kernel
private theorem no65201a1 {u v:ℤ} : ¬ Parameters curve65201a1 u v := by
  apply misses (b:=box65201a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65201a1
private def shape65201o1 : Shape 65201:=doubleShape curve65201a0 curve65201a1 113 577 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no65201a0 no65201a1
theorem viaConic65201 : PowerfulEuclid.Cube.Primitive.SquareGoal 65201:=squareGoal (by decide +kernel) (clearNorm 65201 113 (by norm_num) (by decide) (by decide) [shape65201o0,shape65201o1] (by decide +kernel))
private def curve65281a0 : Chart := ⟨65281,16385535,3117104,763218589301816486920515975784797075689,88982241341462385244295630607355047705,2998582299209348592662898746149341029562720,108196520368331643402663178615013581696,12614431858281289154135996625267354329,-249197468033245278,-105931214776675757444093913746774161137098930001213578523497,-274093094163789655,-116514082810803163701036017844024943962385409239864228735912,324592,19,11⟩
private def box65281a0 := curve65281a0.asBox
private theorem pass65281a0 : window curve65281a0 box65281a0 qs29 0 12=true := by decide +kernel
private theorem no65281a0 {u v:ℤ} : ¬ Parameters curve65281a0 u v := by
  apply misses (b:=box65281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65281a0
private def curve65281a1 : Chart := ⟨65281,16385535,3117104,129649737102162370954817374371408608960334461608093886670299867,15115622651742820162942316150376644014326676939410402688699965,509376228804028144003436385130680779412693293551720543878651729900,-25122920301251215935204869093993418425433677768085593771102034,-2929034733670808001580561008528571549507745227177936018277227,134715314172647224964615707738,-13297013882999245220115980924819565067512892627959674052869629906164864381180465705700237375605,98966518374838819344341121141,-9768445234784790085315424150506217551568352030668169581818506810149846873765970987731418595537,324592,18,11⟩
private def box65281a1 := curve65281a1.asBox
private theorem pass65281a1 : window curve65281a1 box65281a1 qs29 0 12=true := by decide +kernel
private theorem no65281a1 {u v:ℤ} : ¬ Parameters curve65281a1 u v := by
  apply misses (b:=box65281a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65281a1
private def shape65281o0 : Shape 65281:=doubleShape curve65281a0 curve65281a1 97 673 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no65281a0 no65281a1
private def curve65281a2 : Chart := ⟨65281,15060321,7168600,626838130746505028603924919265876233909739,204887414580838685699060027960624829771720,1855810576794727846315429232745945081082997979,-213856958686408562276680174843324930497761,-69900979545067000548620215235399247689621,-6465131625911203143,4093351092414698623436170508653800518522719594963127345610327463,-5917385295075104593,3746549484740070621234980065582226549703060649358786884427030906,324592,21,15⟩
private def box65281a2 := curve65281a2.asBox
private theorem pass65281a2 : window curve65281a2 box65281a2 qs29 0 16=true := by decide +kernel
private theorem no65281a2 {u v:ℤ} : ¬ Parameters curve65281a2 u v := by
  apply misses (b:=box65281a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65281a2
private def curve65281a3 : Chart := ⟨65281,15060321,7168600,932284853900004812293414453849908594506159339968333904272133587,304725293499563800247041420821888876813808794539580704041886040,2760113030125846273938402246808475557101303501690204533403635970243,349650474651657426865177519060934903175760880203180726237888642,114286253889861196460325917051903048821426262865848818878909163,366926636235967895040586824329,379832043823585135531230579067390750290791650212032975883995546101413973191257162427413765073846,-59426172731218401878219522174,-61516288042376457476562127919506949707036719496440478212489246952556906901393522460554206402107,324592,20,16⟩
private def box65281a3 := curve65281a3.asBox
private theorem pass65281a3 : window curve65281a3 box65281a3 qs29 0 17=true := by decide +kernel
private theorem no65281a3 {u v:ℤ} : ¬ Parameters curve65281a3 u v := by
  apply misses (b:=box65281a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65281a3
private def shape65281o1 : Shape 65281:=doubleShape curve65281a2 curve65281a3 97 673 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no65281a2 no65281a3
theorem viaConic65281 : PowerfulEuclid.Cube.Primitive.SquareGoal 65281:=squareGoal (by decide +kernel) (clearNorm 65281 97 (by norm_num) (by decide) (by decide) [shape65281o0,shape65281o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,11,0,3,0,5,3,7,139,3,5,13,3,103,7,3,0,67,3,0,5,3,53,11,3,5,0,3,7,71,3,0]
private def accepted : List ℕ:=[64817,64849,65041,65089,65201,65281]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4049+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4049 {b : ℕ} (lo : 64785≤b) (hi : b<65297) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4049,by omega⟩
  have eq : 16*(4049+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic64817
  · exact viaConic64849
  · exact viaConic65041
  · exact viaConic65089
  · exact viaConic65201
  · exact viaConic65281
#print axioms conicRange4049
end PrimeQuartic191889.AllSmall

import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve72481a0 : Chart := ⟨72481,19181160,3586321,1227918377,646866,5377297842894,-201619647,-106213,118,-104186020633179,1037,-915600876242429,300096,30,5⟩
private def box72481a0 := curve72481a0.asBox
private theorem pass72481a0 : window curve72481a0 box72481a0 qs29 0 6=true := by decide +kernel
private theorem no72481a0 {u v:ℤ} : ¬ Parameters curve72481a0 u v := by
  apply misses (b:=box72481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72481a0
private def shape72481o0 : Shape 72481:=primeShape curve72481a0 (by
  constructor
  · change Nat.Prime 72481;norm_num
  · decide +kernel) no72481a0
theorem viaConic72481 : PowerfulEuclid.Cube.Primitive.SquareGoal 72481:=squareGoal (by decide +kernel) (clearNorm 72481 72481 (by norm_num) (by decide) (by decide) [shape72481o0] (by decide +kernel))
private def curve72497a0 : Chart := ⟨72497,2627327,19342388,18155737747891277215877,256660094947217370193,26184145544560485879371168,1049351914054887888424,14834250507151830229,-405137980,-613124432627860076086170504260429,-1047461471,-1585198751562168303449091786332747,300046,26,18⟩
private def box72497a0 := curve72497a0.asBox
private theorem pass72497a0 : window curve72497a0 box72497a0 qs29 0 19=true := by decide +kernel
private theorem no72497a0 {u v:ℤ} : ¬ Parameters curve72497a0 u v := by
  apply misses (b:=box72497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72497a0
private def shape72497o0 : Shape 72497:=primeShape curve72497a0 (by
  constructor
  · change Nat.Prime 72497;norm_num
  · decide +kernel) no72497a0
theorem viaConic72497 : PowerfulEuclid.Cube.Primitive.SquareGoal 72497:=squareGoal (by decide +kernel) (clearNorm 72497 72497 (by norm_num) (by decide) (by decide) [shape72497o0] (by decide +kernel))
private def curve72577a0 : Chart := ⟨72577,18361567,6719112,18877031275870612,156396144473657,80640439460682721407,-2593253952355941,-21485100801203,-1862293,20630618576192926024360272,-1792721,19859894852491610361697741,299798,14,14⟩
private def box72577a0 := curve72577a0.asBox
private theorem pass72577a0 : window curve72577a0 box72577a0 qs29 0 15=true := by decide +kernel
private theorem no72577a0 {u v:ℤ} : ¬ Parameters curve72577a0 u v := by
  apply misses (b:=box72577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72577a0
private def shape72577o0 : Shape 72577:=primeShape curve72577a0 (by
  constructor
  · change Nat.Prime 72577;norm_num
  · decide +kernel) no72577a0
theorem viaConic72577 : PowerfulEuclid.Cube.Primitive.SquareGoal 72577:=squareGoal (by decide +kernel) (clearNorm 72577 72577 (by norm_num) (by decide) (by decide) [shape72577o0] (by decide +kernel))
private def curve72641a0 : Chart := ⟨72641,12594764,14989255,1190121825953025901905173371467147733958638,358021875213116613163029786897279735181705,1857733002843264189349079513401049083883928704,25211420789824173961805719746660570267837,7584299313838539680588939473224700620997,-7061520871284326092,-277899294765822746049157291931923646723810620466974319287158361,9244146644736235183,363794412012665436823243947425310704687903444861091137450342642,299600,24,23⟩
private def box72641a0 := curve72641a0.asBox
private theorem pass72641a0 : window curve72641a0 box72641a0 qs29 0 24=true := by decide +kernel
private theorem no72641a0 {u v:ℤ} : ¬ Parameters curve72641a0 u v := by
  apply misses (b:=box72641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72641a0
private def curve72641a1 : Chart := ⟨72641,12594764,14989255,57213409098250930790099140953001222628932052535663128193,17211390934468120210128793585285907124370453839538451500,89307864159975702709757206549981327433994729723446083902394,-19632399715366095501039831636732400621074453942110853484,-5905973998204495682680781638597545400054973653517980943,5657621817064335173743047,-173380071740076091804016958328005263478278144278363491454006671444907917524844932710,110531741821501860299611508,-3387289208473730603400868902303296189851949988453065723014689616876294461492171917823,299600,37,14⟩
private def box72641a1 := curve72641a1.asBox
private theorem pass72641a1 : window curve72641a1 box72641a1 qs29 0 15=true := by decide +kernel
private theorem no72641a1 {u v:ℤ} : ¬ Parameters curve72641a1 u v := by
  apply misses (b:=box72641a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72641a1
private def shape72641o0 : Shape 72641:=doubleShape curve72641a0 curve72641a1 17 4273 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no72641a0 no72641a1
private def shape72641o1 : Shape 72641:=badShape 72641 17 13644020 14040889 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic72641 : PowerfulEuclid.Cube.Primitive.SquareGoal 72641:=squareGoal (by decide +kernel) (clearNorm 72641 17 (by norm_num) (by decide) (by decide) [shape72641o0,shape72641o1] (by decide +kernel))
private def curve72673a0 : Chart := ⟨72673,6426199,18507204,588251141511463850815,70153370985336131763,815222892838805425052128,-90607265484096977717,-10805597577151192178,-19979606,2508785503779070135916024153951,231609969,-29082642208155647164830784996453,299501,26,19⟩
private def box72673a0 := curve72673a0.asBox
private theorem pass72673a0 : window curve72673a0 box72673a0 qs29 0 20=true := by decide +kernel
private theorem no72673a0 {u v:ℤ} : ¬ Parameters curve72673a0 u v := by
  apply misses (b:=box72673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72673a0
private def shape72673o0 : Shape 72673:=primeShape curve72673a0 (by
  constructor
  · change Nat.Prime 72673;norm_num
  · decide +kernel) no72673a0
theorem viaConic72673 : PowerfulEuclid.Cube.Primitive.SquareGoal 72673:=squareGoal (by decide +kernel) (clearNorm 72673 72673 (by norm_num) (by decide) (by decide) [shape72673o0] (by decide +kernel))
private def curve72689a0 : Chart := ⟨72689,18506720,6447287,22351488388740279,6965186944396526,79627040789829150002,9321209792693515,2904682123395229,-875753,-29080913492072920227987437,1527229,50714316058963011130842858,299451,33,7⟩
private def box72689a0 := curve72689a0.asBox
private theorem pass72689a0 : window curve72689a0 box72689a0 qs29 0 8=true := by decide +kernel
private theorem no72689a0 {u v:ℤ} : ¬ Parameters curve72689a0 u v := by
  apply misses (b:=box72689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72689a0
private def shape72689o0 : Shape 72689:=primeShape curve72689a0 (by
  constructor
  · change Nat.Prime 72689;norm_num
  · decide +kernel) no72689a0
theorem viaConic72689 : PowerfulEuclid.Cube.Primitive.SquareGoal 72689:=squareGoal (by decide +kernel) (clearNorm 72689 72689 (by norm_num) (by decide) (by decide) [shape72689o0] (by decide +kernel))
private def curve72817a0 : Chart := ⟨72817,18219448,7358697,22902715927269550483,56950906984896782,97659980183346485310666,-11311034355389734775,-28126518598162203,-19198579,925978817868854043462472068054,-53009388,2556729351489577280968088591069,299056,48,3⟩
private def box72817a0 := curve72817a0.asBox
private theorem pass72817a0 : window curve72817a0 box72817a0 qs29 0 4=true := by decide +kernel
private theorem no72817a0 {u v:ℤ} : ¬ Parameters curve72817a0 u v := by
  apply misses (b:=box72817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72817a0
private def shape72817o0 : Shape 72817:=primeShape curve72817a0 (by
  constructor
  · change Nat.Prime 72817;norm_num
  · decide +kernel) no72817a0
theorem viaConic72817 : PowerfulEuclid.Cube.Primitive.SquareGoal 72817:=squareGoal (by decide +kernel) (clearNorm 72817 72817 (by norm_num) (by decide) (by decide) [shape72817o0] (by decide +kernel))
private def curve72913a0 : Chart := ⟨72913,18373276,7074639,25013561759001005317710707067103817820389888,2124026574654831093297348467474640616422075,103252724448815051757461555095623237399153890062,-1856402932243569829878819678152229212508275,-157636453350495259482023542703930252877673,-54780413804991917488,419781734286768566627875278602530969745516214686532243414459769627,26806893619162474733,-205420943594031217948459159183986278632033454773205466116244998784,298761,17,11⟩
private def box72913a0 := curve72913a0.asBox
private theorem pass72913a0 : window curve72913a0 box72913a0 qs29 0 12=true := by decide +kernel
private theorem no72913a0 {u v:ℤ} : ¬ Parameters curve72913a0 u v := by
  apply misses (b:=box72913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72913a0
private def curve72913a1 : Chart := ⟨72913,18373276,7074639,1365841267372758389468284382832034551570054527282495203928506,115980409971165934167905166243325716836093531706490268408535,5638014824987040892577850963291132789861539295886233809120651384,412840762290365665506671254259636338869946560749607562694311,35056372952727393391076815060204306744944557168861639080981,14567353816407910318372606759,24824998053383065755261191154463648359679269531483382639682049924766257554415772505481799327,392563532230220550198009279,668988276543932495606198744086803198379324616344528570595800618200173082007855216141200526,298761,16,12⟩
private def box72913a1 := curve72913a1.asBox
private theorem pass72913a1 : window curve72913a1 box72913a1 qs29 0 13=true := by decide +kernel
private theorem no72913a1 {u v:ℤ} : ¬ Parameters curve72913a1 u v := by
  apply misses (b:=box72913a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72913a1
private def shape72913o0 : Shape 72913:=doubleShape curve72913a0 curve72913a1 17 4289 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no72913a0 no72913a1
private def shape72913o1 : Shape 72913:=badShape 72913 17 8889804 17566991 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic72913 : PowerfulEuclid.Cube.Primitive.SquareGoal 72913:=squareGoal (by decide +kernel) (clearNorm 72913 17 (by norm_num) (by decide) (by decide) [shape72913o0,shape72913o1] (by decide +kernel))
private def curve72929a0 : Chart := ⟨72929,16459945,10814492,2245143939962384522523656018838926545566437311,996378252675821455685710022192288835565797780,4271291317330686738576289619253137433343030318475,-928204064952086579363914896094297177102725260,-411930089604432960790893963508212516728717009,-16975299488779694281,29976154219773071982791063146561265505837482404431951139513122346659,5828138190606066124215,-10291728244985189383490627336412393405743593654876846528944279979857764,298712,324,1⟩
private def box72929a0 := curve72929a0.asBox
private theorem pass72929a0 : window curve72929a0 box72929a0 qs29 0 2=true := by decide +kernel
private theorem no72929a0 {u v:ℤ} : ¬ Parameters curve72929a0 u v := by
  apply misses (b:=box72929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72929a0
private def curve72929a1 : Chart := ⟨72929,16459945,10814492,92336119663547332859241345874792432808107084581877882495441894676606087,40978086051254362082068785775348986723850128390924541520288221065902460,175665559421337039580103577642722265073763412482473878533101858469643702355,-18757841266911676158446555154198822969719053109017339904051828131820260,-8324591030813376860219311201763790919018197045065431816295516644930777,345764264852428400512467084660818,-12338943231146743522109541188300125145025104930765625609833827411576071473625606286539679700502737245649837,12469913808220638543528457522607075,-445001332461574412813385435117570230947055888144103711001390688908407935785972003155842621909525185305571732,298712,113,4⟩
private def box72929a1 := curve72929a1.asBox
private theorem pass72929a1 : window curve72929a1 box72929a1 qs29 0 5=true := by decide +kernel
private theorem no72929a1 {u v:ℤ} : ¬ Parameters curve72929a1 u v := by
  apply misses (b:=box72929a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72929a1
private def shape72929o0 : Shape 72929:=doubleShape curve72929a0 curve72929a1 233 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no72929a0 no72929a1
private def shape72929o1 : Shape 72929:=badShape 72929 233 13419380 14415383 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic72929 : PowerfulEuclid.Cube.Primitive.SquareGoal 72929:=squareGoal (by decide +kernel) (clearNorm 72929 233 (by norm_num) (by decide) (by decide) [shape72929o0,shape72929o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,0,3,29,5,3,0,229,3,5,0,3,0,0,3,11,7,3,53,5,3,0,173,3,5,31,3,0,0,3,7]
private def accepted : List ℕ:=[72481,72497,72577,72641,72673,72689,72817,72913,72929]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4529+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4529 {b : ℕ} (lo : 72465≤b) (hi : b<72977) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4529,by omega⟩
  have eq : 16*(4529+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic72481
  · exact viaConic72497
  · exact viaConic72577
  · exact viaConic72641
  · exact viaConic72673
  · exact viaConic72689
  · exact viaConic72817
  · exact viaConic72913
  · exact viaConic72929
#print axioms conicRange4529
end PrimeQuartic191889.AllSmall

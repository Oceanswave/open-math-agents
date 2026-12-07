import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve103217a0 : Chart := ⟨103217,28199743,17447708,2454173096726068112577484,1329586922254278510877769,2475787248954128773556857393,769169506853436078846659,416709692838447462892733,-3835526257,-2976152285641220450609423565103139643,8957596714,6950590387842933672120751648970408479,230205,30,23⟩
private def box103217a0 := curve103217a0.asBox
private theorem pass103217a0 : window curve103217a0 box103217a0 qs29 0 24=true := by decide +kernel
private theorem no103217a0 {u v:ℤ} : ¬ Parameters curve103217a0 u v := by
  apply misses (b:=box103217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103217a0
private def shape103217o0 : Shape 103217:=primeShape curve103217a0 (by
  constructor
  · change Nat.Prime 103217;norm_num
  · decide +kernel) no103217a0
theorem viaConic103217 : PowerfulEuclid.Cube.Primitive.SquareGoal 103217:=squareGoal (by decide +kernel) (clearNorm 103217 103217 (by norm_num) (by decide) (by decide) [shape103217o0] (by decide +kernel))
private def curve103361a0 : Chart := ⟨103361,31845440,9493409,309347557038935686007888631069977705169779,154046895985128203657616803380639768833370,1177698383094368653289014010876097984733904470,-135541025734016371211008278699277638160837,-67495843486934691062198014788287543175291,1001320903830979513,-516691644715187564152009004324808144615250837984731583431150427,-8520033518943086670,4396422880106292227288475170201095351840197165606204580128415507,229964,20,9⟩
private def box103361a0 := curve103361a0.asBox
private theorem pass103361a0 : window curve103361a0 box103361a0 qs29 0 10=true := by decide +kernel
private theorem no103361a0 {u v:ℤ} : ¬ Parameters curve103361a0 u v := by
  apply misses (b:=box103361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103361a0
private def curve103361a1 : Chart := ⟨103361,31845440,9493409,685945204698096494424111930266471260503136643919535744822379,341582557208308457754885432875739489972493947954730500411592,2611420520652186083745074770965171750914936087840130039045409316,203473317940202883832188855092608231089800685905124938917350,101324327059424311817915786533946893555852048849234082824019,309196575700814721741881378,239513242721174520175446846973786114242164793231902522106765803735796024038560850805079867,8762667971530215537608894735,6787833972589005934061479063813013405608851429343925424954995159800563272960110163401597707,229964,14,13⟩
private def box103361a1 := curve103361a1.asBox
private theorem pass103361a1 : window curve103361a1 box103361a1 qs29 0 14=true := by decide +kernel
private theorem no103361a1 {u v:ℤ} : ¬ Parameters curve103361a1 u v := by
  apply misses (b:=box103361a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103361a1
private def shape103361o0 : Shape 103361:=doubleShape curve103361a0 curve103361a1 41 2521 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no103361a0 no103361a1
private def curve103361a2 : Chart := ⟨103361,12147320,30930559,2625632691860870987633711033344674637326496242951,81554065771506302037168397735351970942202118940,8391412495659961510487285199538896645786728363652880,-993498787642821046606410413470970332879070128565,-30858796709264828905475194521800717418655691549,11951158064555222551351,-37947085940202808648605393492744079231569581620938922661585971274658499125,-14065382222827916954629,44660129596513339577145881907835042950892393300452703127505699071726247224,229964,15,12⟩
private def box103361a2 := curve103361a2.asBox
private theorem pass103361a2 : window curve103361a2 box103361a2 qs29 0 13=true := by decide +kernel
private theorem no103361a2 {u v:ℤ} : ¬ Parameters curve103361a2 u v := by
  apply misses (b:=box103361a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103361a2
private def curve103361a3 : Chart := ⟨103361,12147320,30930559,1974546089392018487397459837601390116853207947440986573244360166631,61330841188026395115337002849496738389603453630906492124561582588,6310566888943942090239930000423527272574400087178568405694048431090056,-19989986058647674573395712268457148348135839331908459669043901691,-620903541781230386881710169718206989043776570437276020449630197,-1850979912039582824125907286271,118253851851888343708833978847812146355034274360228611981961316774361534040036101735463888082403646,18671852711760451654775243093250,-1192891662418852905086859655578544636256956577393790663187326166323175149236713683213761188664820869,229964,18,10⟩
private def box103361a3 := curve103361a3.asBox
private theorem pass103361a3 : window curve103361a3 box103361a3 qs29 0 11=true := by decide +kernel
private theorem no103361a3 {u v:ℤ} : ¬ Parameters curve103361a3 u v := by
  apply misses (b:=box103361a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103361a3
private def shape103361o1 : Shape 103361:=doubleShape curve103361a2 curve103361a3 41 2521 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no103361a2 no103361a3
theorem viaConic103361 : PowerfulEuclid.Cube.Primitive.SquareGoal 103361:=squareGoal (by decide +kernel) (clearNorm 103361 41 (by norm_num) (by decide) (by decide) [shape103361o0,shape103361o1] (by decide +kernel))
private def curve103393a0 : Chart := ⟨103393,32658769,6219936,15312100438974432218167,480050058842084358784,86938037320279530055003281,5659140397667473000231,177419857695097719815,-338386807,-10872738758239439413826135646529592,-2805627186,-90147874607866886243087220735609559,229911,43,2⟩
private def box103393a0 := curve103393a0.asBox
private theorem pass103393a0 : window curve103393a0 box103393a0 qs29 0 3=true := by decide +kernel
private theorem no103393a0 {u v:ℤ} : ¬ Parameters curve103393a0 u v := by
  apply misses (b:=box103393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103393a0
private def shape103393o0 : Shape 103393:=primeShape curve103393a0 (by
  constructor
  · change Nat.Prime 103393;norm_num
  · decide +kernel) no103393a0
theorem viaConic103393 : PowerfulEuclid.Cube.Primitive.SquareGoal 103393:=squareGoal (by decide +kernel) (clearNorm 103393 103393 (by norm_num) (by decide) (by decide) [shape103393o0] (by decide +kernel))
private def curve103409a0 : Chart := ⟨103409,31320448,11172535,73262893783,780448,410011842802760,8856248191,94343,1111,55065066774770142,3657,181253779653766345,229884,11,9⟩
private def box103409a0 := curve103409a0.asBox
private theorem pass103409a0 : window curve103409a0 box103409a0 qs29 0 10=true := by decide +kernel
private theorem no103409a0 {u v:ℤ} : ¬ Parameters curve103409a0 u v := by
  apply misses (b:=box103409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103409a0
private def shape103409o0 : Shape 103409:=primeShape curve103409a0 (by
  constructor
  · change Nat.Prime 103409;norm_num
  · decide +kernel) no103409a0
theorem viaConic103409 : PowerfulEuclid.Cube.Primitive.SquareGoal 103409:=squareGoal (by decide +kernel) (clearNorm 103409 103409 (by norm_num) (by decide) (by decide) [shape103409o0] (by decide +kernel))
private def curve103457a0 : Chart := ⟨103457,33094217,3479852,573139197037,119107668992,3150629978522663,-118387994937,-24602955419,3059,-1990785332649725693,12840,-8356222187388845341,229804,29,3⟩
private def box103457a0 := curve103457a0.asBox
private theorem pass103457a0 : window curve103457a0 box103457a0 qs29 0 4=true := by decide +kernel
private theorem no103457a0 {u v:ℤ} : ¬ Parameters curve103457a0 u v := by
  apply misses (b:=box103457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103457a0
private def shape103457o0 : Shape 103457:=primeShape curve103457a0 (by
  constructor
  · change Nat.Prime 103457;norm_num
  · decide +kernel) no103457a0
theorem viaConic103457 : PowerfulEuclid.Cube.Primitive.SquareGoal 103457:=squareGoal (by decide +kernel) (clearNorm 103457 103457 (by norm_num) (by decide) (by decide) [shape103457o0] (by decide +kernel))
private def curve103553a0 : Chart := ⟨103553,22124216,24918689,2181089564431244761298,36568408267143354121,10061992238031439114932278,459902503655027058769,7710780332454602725,-41565773,-88188532024652192107321819317761,-999448595,-2120492368255755492994990891423578,229644,22,6⟩
private def box103553a0 := curve103553a0.asBox
private theorem pass103553a0 : window curve103553a0 box103553a0 qs29 0 7=true := by decide +kernel
private theorem no103553a0 {u v:ℤ} : ¬ Parameters curve103553a0 u v := by
  apply misses (b:=box103553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103553a0
private def shape103553o0 : Shape 103553:=primeShape curve103553a0 (by
  constructor
  · change Nat.Prime 103553;norm_num
  · decide +kernel) no103553a0
theorem viaConic103553 : PowerfulEuclid.Cube.Primitive.SquareGoal 103553:=squareGoal (by decide +kernel) (clearNorm 103553 103553 (by norm_num) (by decide) (by decide) [shape103553o0] (by decide +kernel))
private def curve103681a0 : Chart := ⟨103681,33377121,715960,389965948448855,1426337187408,2252755927534578009,-188929776131937,-691028451529,229354,-250319212247503300058371,82335,-89861229106090080008659,229432,10,8⟩
private def box103681a0 := curve103681a0.asBox
private theorem pass103681a0 : window curve103681a0 box103681a0 qs29 0 9=true := by decide +kernel
private theorem no103681a0 {u v:ℤ} : ¬ Parameters curve103681a0 u v := by
  apply misses (b:=box103681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103681a0
private def shape103681o0 : Shape 103681:=primeShape curve103681a0 (by
  constructor
  · change Nat.Prime 103681;norm_num
  · decide +kernel) no103681a0
theorem viaConic103681 : PowerfulEuclid.Cube.Primitive.SquareGoal 103681:=squareGoal (by decide +kernel) (clearNorm 103681 103681 (by norm_num) (by decide) (by decide) [shape103681o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,7,0,3,223,5,3,53,7,3,5,0,3,0,0,3,13,0,3,37,5,3,7,0,3,5,211,3,31,7,3,0]
private def accepted : List ℕ:=[103217,103361,103393,103409,103457,103553,103681]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6449+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6449 {b : ℕ} (lo : 103185≤b) (hi : b<103697) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6449,by omega⟩
  have eq : 16*(6449+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic103217
  · exact viaConic103361
  · exact viaConic103393
  · exact viaConic103409
  · exact viaConic103457
  · exact viaConic103553
  · exact viaConic103681
#print axioms conicRange6449
end PrimeQuartic191889.AllSmall

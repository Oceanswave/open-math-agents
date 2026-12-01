import PascalQuartic

namespace PascalTwoStep.Case012
open PascalQuartic
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private def tree : Tree :=
  (.cycle (.cycle (.split (.cycle (.cycle (.split (.cycle (.cycle (.split .leaf .leaf))) (.cycle (.cycle
    (.split .leaf (.split (.cycle (.cycle (.split (.cycle (.cycle (.split (.cycle (.cycle (.split (.cycle
    (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle
    (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle
    (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle
    (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf
    .leaf))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) .leaf))) (.split (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.split (.split (.cycle (.split
    (.cycle (.cycle (.split (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle
    (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.split (.cycle (.cycle (.split .leaf
    .leaf))) .leaf)))))))))))))))))))))))))))))))))) .leaf))) (.cycle (.cycle (.split (.cycle (.cycle
    (.split .leaf .leaf))) .leaf))))) .leaf) .leaf))))))))) (.cycle (.cycle (.split (.cycle (.cycle
    (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.split (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle
    (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle
    (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    .leaf)))))))))))))))))))))))))))))))))))))))))) .leaf)))))))))))))))))))))))))))) .leaf)))))))
    (.cycle (.cycle (.split (.cycle (.cycle (.split (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle
    (.cycle (.split .leaf (.split (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle
    (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle
    (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    .leaf)))))))))))))))))))))))))))))))))))) .leaf)))))))))))))))))))))))))))) .leaf))) (.cycle (.cycle
    (.split (.cycle (.cycle (.split .leaf (.cycle (.split (.cycle (.cycle (.split (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle
    (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle
    (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    (.split (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    .leaf))))))))) .leaf)))))))))))))))))))))))))))))))))))))))))))))))))))) .leaf))) (.cycle (.split
    .leaf (.cycle (.split (.cycle (.cycle (.split (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.split (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle
    (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle
    (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split .leaf (.cycle (.cycle (.split
    .leaf .leaf))))))))))))))))))))))))))))))))) .leaf)))))))))))))))))))))) .leaf))) (.cycle (.cycle
    (.split (.cycle (.cycle (.split .leaf (.split (.split (.split (.split (.cycle (.cycle (.split .leaf
    (.cycle (.cycle (.split .leaf (.split (.split (.split (.cycle (.cycle (.split .leaf (.cycle (.cycle
    (.split .leaf .leaf)))))) .leaf) .leaf) .leaf))))))) .leaf) .leaf) .leaf) .leaf)))) .leaf))))))))))))
    .leaf))))))))) (.cycle (.cycle (.split (.cycle (.cycle (.split .leaf (.split .leaf .leaf))))
    .leaf)))))))))) (.cycle (.cycle (.split (.cycle (.cycle (.split .leaf .leaf))) .leaf))))))

def q0 : Quartic :=
  ⟨1953516415588352000000000, 3614071930067968000000000, -240795685108736000000000,
    1847624430119424000000000, -884314656617472000000000, 2726507133445632000000000,
    388095243639808000000000, -617771678708736000000000, 1693951624645632000000000,
    -831193865600000000000000, 957521980000000000000000, -2605396233600000000000000,
    4967444491200000000000000, -3462337392000000000000000, 756495652000000000000000⟩

theorem positive0 {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ q0.val x y z :=
  Tree.sound tree q0 (by decide +kernel) hx hy hz

def q1 : Quartic :=
  ⟨6205697920256000000000000, 11713826251904000000000000, -541073940608000000000000,
    6523400455872000000000000, -2163094751616000000000000, 8616109221696000000000000,
    1777379844224000000000000, -1322138702208000000000000, 5613859936896000000000000,
    -2461775849600000000000000, 3031594676000000000000000, -7457034217600000000000000,
    14997750715200000000000000, -10218692176000000000000000, 2269486956000000000000000⟩

theorem positive1 {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ q1.val x y z :=
  Tree.sound tree q1 (by decide +kernel) hx hy hz

def q2 : Quartic :=
  ⟨6555335456000000000000000, 12607520080000000000000000, -346655184000000000000000,
    7540943736000000000000000, -1639951344000000000000000, 9050396232000000000000000,
    2418749200000000000000000, -758378736000000000000000, 6148876368000000000000000,
    -2428199376000000000000000, 3199477044000000000000000, -7087255376000000000000000,
    15098480136000000000000000, -10050372176000000000000000, 2269486956000000000000000⟩

theorem positive2 {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ q2.val x y z :=
  Tree.sound tree q2 (by decide +kernel) hx hy hz

def q3 : Quartic :=
  ⟨2303452000000000000000000, 4508585392000000000000000, -46153392000000000000000,
    2865950088000000000000000, -360724176000000000000000, 3160905912000000000000000,
    1029725392000000000000000, -53788176000000000000000, 2229079824000000000000000,
    -797617392000000000000000, 1125404348000000000000000, -2235617392000000000000000,
    5068173912000000000000000, -3294017392000000000000000, 756495652000000000000000⟩

theorem positive3 {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ q3.val x y z :=
  Tree.sound tree q3 (by decide +kernel) hx hy hz

end PascalTwoStep.Case012

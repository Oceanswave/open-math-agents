import BoxCheck145
import BoxCheck147
import BoxCheck148
import BoxCheck149
import BoxCheck150
import BoxCheck151
import BoxCheck152
import BoxCheck153
import BoxCheck154
import BoxCheck155
import BoxCheck156
import BoxCheck157
import BoxCheck158
import BoxCheck159
import BoxCheck160
import BoxCheck161
import BoxGlue1
import BoxGlue4
import BoxGlue5
import BoxGlue8
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint576 : Cert ws 64 (⟨⟨-58720256,268435456,134217728,234881024⟩,⟨-50331648,268435456,167772160,243269632⟩⟩ : Region) (List.range 256) := divideCert .c leaf583 joint575
theorem joint577 : Cert ws 64 (⟨⟨-58720256,268435456,134217728,243269632⟩,⟨-50331648,268435456,167772160,251658240⟩⟩ : Region) (List.range 256) := divideCert .c leaf588 leaf589
theorem joint578 : Cert ws 64 (⟨⟨-58720256,268435456,134217728,234881024⟩,⟨-50331648,268435456,167772160,251658240⟩⟩ : Region) (List.range 256) := divideCert .d joint576 joint577
theorem joint579 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,234881024⟩,⟨-50331648,268435456,167772160,251658240⟩⟩ : Region) (List.range 256) := divideCert .a joint572 joint578
theorem joint580 : Cert ws 64 (⟨⟨-58720256,268435456,167772160,234881024⟩,⟨-50331648,268435456,184549376,243269632⟩⟩ : Region) (List.range 256) := divideCert .a leaf591 leaf592
theorem joint581 : Cert ws 64 (⟨⟨-58720256,268435456,167772160,234881024⟩,⟨-50331648,268435456,201326592,243269632⟩⟩ : Region) (List.range 256) := divideCert .c joint580 leaf593
theorem joint582 : Cert ws 64 (⟨⟨-58720256,268435456,167772160,234881024⟩,⟨-50331648,268435456,201326592,251658240⟩⟩ : Region) (List.range 256) := divideCert .d joint581 leaf594
theorem joint583 : Cert ws 64 (⟨⟨-67108864,268435456,167772160,234881024⟩,⟨-50331648,268435456,201326592,251658240⟩⟩ : Region) (List.range 256) := divideCert .a leaf590 joint582
theorem joint584 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,234881024⟩,⟨-50331648,268435456,201326592,251658240⟩⟩ : Region) (List.range 256) := divideCert .c joint579 joint583
theorem joint585 : Cert ws 64 (⟨⟨-58720256,268435456,134217728,251658240⟩,⟨-50331648,268435456,167772160,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf596 leaf597
theorem joint586 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,251658240⟩,⟨-50331648,268435456,167772160,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf595 joint585
theorem joint587 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,251658240⟩,⟨-50331648,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint586 leaf598
theorem joint588 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,234881024⟩,⟨-50331648,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint584 joint587
theorem joint589 : Cert ws 64 (⟨⟨-50331648,268435456,167772160,234881024⟩,⟨-33554432,268435456,201326592,251658240⟩⟩ : Region) (List.range 256) := divideCert .a leaf600 leaf601
theorem joint590 : Cert ws 64 (⟨⟨-50331648,268435456,134217728,234881024⟩,⟨-33554432,268435456,201326592,251658240⟩⟩ : Region) (List.range 256) := divideCert .c leaf599 joint589
theorem joint591 : Cert ws 64 (⟨⟨-50331648,268435456,134217728,234881024⟩,⟨-33554432,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint590 leaf602
theorem joint592 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,234881024⟩,⟨-33554432,268435456,201326592,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint588 joint591
theorem joint593 : Cert ws 64 (⟨⟨-50331648,268435456,201326592,234881024⟩,⟨-33554432,268435456,234881024,251658240⟩⟩ : Region) (List.range 256) := divideCert .a leaf604 leaf605
theorem joint594 : Cert ws 64 (⟨⟨-50331648,268435456,201326592,234881024⟩,⟨-33554432,268435456,234881024,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint593 leaf606
theorem joint595 : Cert ws 64 (⟨⟨-50331648,268435456,201326592,234881024⟩,⟨-33554432,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint594 leaf607
theorem joint596 : Cert ws 64 (⟨⟨-67108864,268435456,201326592,234881024⟩,⟨-33554432,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf603 joint595
theorem joint597 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,234881024⟩,⟨-33554432,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint592 joint596
theorem joint598 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,201326592⟩,⟨-33554432,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint558 joint597
theorem joint599 : Cert ws 64 (⟨⟨-33554432,268435456,234881024,209715200⟩,⟨-25165824,268435456,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .c leaf611 leaf612
theorem joint600 : Cert ws 64 (⟨⟨-33554432,268435456,234881024,201326592⟩,⟨-25165824,268435456,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .d leaf610 joint599
theorem joint601 : Cert ws 64 (⟨⟨-33554432,268435456,234881024,201326592⟩,⟨-16777216,268435456,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .a joint600 leaf613
theorem joint602 : Cert ws 64 (⟨⟨-33554432,268435456,201326592,201326592⟩,⟨-16777216,268435456,268435456,218103808⟩⟩ : Region) (List.range 256) := divideCert .c leaf609 joint601
theorem joint603 : Cert ws 64 (⟨⟨-33554432,268435456,201326592,218103808⟩,⟨-25165824,268435456,234881024,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf614 leaf615
theorem joint604 : Cert ws 64 (⟨⟨-33554432,268435456,201326592,218103808⟩,⟨-16777216,268435456,234881024,234881024⟩⟩ : Region) (List.range 256) := divideCert .a joint603 leaf616
theorem joint605 : Cert ws 64 (⟨⟨-25165824,268435456,234881024,218103808⟩,⟨-16777216,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf618 leaf619
theorem joint606 : Cert ws 64 (⟨⟨-33554432,268435456,234881024,218103808⟩,⟨-16777216,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf617 joint605
theorem joint607 : Cert ws 64 (⟨⟨-33554432,268435456,201326592,218103808⟩,⟨-16777216,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .c joint604 joint606
theorem joint608 : Cert ws 64 (⟨⟨-33554432,268435456,201326592,201326592⟩,⟨-16777216,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .d joint602 joint607
theorem joint609 : Cert ws 64 (⟨⟨-16777216,268435456,234881024,218103808⟩,⟨0,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .a leaf622 leaf623
theorem joint610 : Cert ws 64 (⟨⟨-16777216,268435456,201326592,218103808⟩,⟨0,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .c leaf621 joint609
theorem joint611 : Cert ws 64 (⟨⟨-16777216,268435456,201326592,201326592⟩,⟨0,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .d leaf620 joint610
theorem joint612 : Cert ws 64 (⟨⟨-33554432,268435456,201326592,201326592⟩,⟨0,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .a joint608 joint611
theorem joint613 : Cert ws 64 (⟨⟨-33554432,268435456,134217728,201326592⟩,⟨0,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .c leaf608 joint612
theorem joint614 : Cert ws 64 (⟨⟨-33554432,268435456,134217728,234881024⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf624 leaf625
theorem joint615 : Cert ws 64 (⟨⟨-33554432,268435456,134217728,201326592⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint613 joint614
theorem joint616 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,201326592⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint598 joint615
theorem joint617 : Cert ws 64 (⟨⟨-67108864,268435456,0,201326592⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint362 joint616
theorem joint618 : Cert ws 64 (⟨⟨-67108864,268435456,0,134217728⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint337 joint617
theorem joint619 : Cert ws 64 (⟨⟨-134217728,268435456,0,134217728⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint310 joint618
theorem joint620 : Cert ws 64 (⟨⟨-134217728,268435456,0,0⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint113 joint619
theorem joint621 : Cert ws 64 (⟨⟨-268435456,268435456,0,0⟩,⟨0,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint96 joint620
theorem joint622 : Cert ws 64 (⟨⟨-268435456,268435456,0,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint621 leaf626
theorem joint623 : Cert ws 64 (⟨⟨-8388608,117440512,268435456,0⟩,⟨0,125829120,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .d leaf636 leaf637
theorem joint624 : Cert ws 64 (⟨⟨-8388608,117440512,268435456,0⟩,⟨0,134217728,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .b joint623 leaf638
theorem joint625 : Cert ws 64 (⟨⟨-16777216,117440512,268435456,0⟩,⟨0,134217728,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a leaf635 joint624
theorem joint626 : Cert ws 64 (⟨⟨-8388608,125829120,268435456,16777216⟩,⟨0,134217728,268435456,25165824⟩⟩ : Region) (List.range 256) := divideCert .a leaf641 leaf642
theorem joint627 : Cert ws 64 (⟨⟨-8388608,125829120,268435456,25165824⟩,⟨0,134217728,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf643 leaf644
theorem joint628 : Cert ws 64 (⟨⟨-8388608,125829120,268435456,16777216⟩,⟨0,134217728,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint626 joint627
theorem joint629 : Cert ws 64 (⟨⟨-8388608,117440512,268435456,16777216⟩,⟨0,134217728,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf640 joint628
theorem joint630 : Cert ws 64 (⟨⟨-16777216,117440512,268435456,16777216⟩,⟨0,134217728,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf639 joint629
theorem joint631 : Cert ws 64 (⟨⟨-16777216,117440512,268435456,0⟩,⟨0,134217728,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint625 joint630
theorem joint632 : Cert ws 64 (⟨⟨-16777216,100663296,268435456,0⟩,⟨0,134217728,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf634 joint631
theorem joint633 : Cert ws 64 (⟨⟨-33554432,100663296,268435456,0⟩,⟨0,134217728,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf633 joint632
theorem joint634 : Cert ws 64 (⟨⟨-33554432,100663296,268435456,0⟩,⟨0,134217728,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint633 leaf645
theorem joint635 : Cert ws 64 (⟨⟨-33554432,67108864,268435456,0⟩,⟨0,134217728,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b leaf632 joint634
theorem joint636 : Cert ws 64 (⟨⟨-67108864,67108864,268435456,0⟩,⟨0,134217728,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf631 joint635
theorem joint637 : Cert ws 64 (⟨⟨-67108864,67108864,268435456,0⟩,⟨0,134217728,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint636 leaf646
theorem joint638 : Cert ws 64 (⟨⟨-67108864,0,268435456,0⟩,⟨0,134217728,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b leaf630 joint637
theorem joint639 : Cert ws 64 (⟨⟨-134217728,0,268435456,0⟩,⟨0,134217728,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a leaf629 joint638
end MinkowskiProjective.Bounds.Eight

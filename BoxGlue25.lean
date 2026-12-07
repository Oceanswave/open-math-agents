import BoxCheck310
import BoxCheck402
import BoxCheck403
import BoxCheck404
import BoxCheck405
import BoxCheck406
import BoxCheck407
import BoxCheck408
import BoxCheck409
import BoxCheck410
import BoxCheck411
import BoxCheck412
import BoxCheck413
import BoxCheck414
import BoxCheck415
import BoxCheck416
import BoxCheck417
import BoxCheck418
import BoxGlue19
import BoxGlue22
import BoxGlue24
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint1600 : Cert ws 64 (⟨⟨0,234881024,268435456,201326592⟩,⟨33554432,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := divideCert .b leaf1609 joint1599
theorem joint1601 : Cert ws 64 (⟨⟨0,234881024,268435456,201326592⟩,⟨33554432,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint1600 leaf1613
theorem joint1602 : Cert ws 64 (⟨⟨0,201326592,268435456,201326592⟩,⟨33554432,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1608 joint1601
theorem joint1603 : Cert ws 64 (⟨⟨0,201326592,268435456,201326592⟩,⟨67108864,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1602 leaf1614
theorem joint1604 : Cert ws 64 (⟨⟨0,201326592,268435456,134217728⟩,⟨67108864,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint1597 joint1603
theorem joint1605 : Cert ws 64 (⟨⟨0,134217728,268435456,134217728⟩,⟨67108864,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1565 joint1604
theorem joint1606 : Cert ws 64 (⟨⟨67108864,167772160,268435456,134217728⟩,⟨134217728,201326592,268435456,167772160⟩⟩ : Region) (List.range 256) := divideCert .a leaf1616 leaf1617
theorem joint1607 : Cert ws 64 (⟨⟨67108864,167772160,268435456,134217728⟩,⟨134217728,201326592,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .d joint1606 leaf1618
theorem joint1608 : Cert ws 64 (⟨⟨67108864,134217728,268435456,134217728⟩,⟨134217728,201326592,268435456,201326592⟩⟩ : Region) (List.range 256) := divideCert .b leaf1615 joint1607
theorem joint1609 : Cert ws 64 (⟨⟨67108864,134217728,268435456,134217728⟩,⟨134217728,201326592,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint1608 leaf1619
theorem joint1610 : Cert ws 64 (⟨⟨67108864,134217728,268435456,134217728⟩,⟨134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1609 leaf1620
theorem joint1611 : Cert ws 64 (⟨⟨0,134217728,268435456,134217728⟩,⟨134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1605 joint1610
theorem joint1612 : Cert ws 64 (⟨⟨0,134217728,268435456,0⟩,⟨134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint1543 joint1611
theorem joint1613 : Cert ws 64 (⟨⟨0,0,268435456,0⟩,⟨134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1443 joint1612
theorem joint1614 : Cert ws 64 (⟨⟨134217728,16777216,268435456,0⟩,⟨167772160,33554432,268435456,16777216⟩⟩ : Region) (List.range 256) := divideCert .a leaf1622 leaf1623
theorem joint1615 : Cert ws 64 (⟨⟨134217728,16777216,268435456,0⟩,⟨167772160,33554432,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d joint1614 leaf1624
theorem joint1616 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨167772160,33554432,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b leaf1621 joint1615
theorem joint1617 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨201326592,33554432,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a joint1616 leaf1625
theorem joint1618 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨201326592,33554432,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint1617 leaf1626
theorem joint1619 : Cert ws 64 (⟨⟨134217728,33554432,268435456,16777216⟩,⟨167772160,50331648,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a leaf1628 leaf1629
theorem joint1620 : Cert ws 64 (⟨⟨134217728,33554432,268435456,0⟩,⟨167772160,50331648,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .d leaf1627 joint1619
theorem joint1621 : Cert ws 64 (⟨⟨134217728,33554432,268435456,0⟩,⟨167772160,67108864,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .b joint1620 leaf1630
theorem joint1622 : Cert ws 64 (⟨⟨134217728,33554432,268435456,0⟩,⟨201326592,67108864,268435456,33554432⟩⟩ : Region) (List.range 256) := divideCert .a joint1621 leaf1631
theorem joint1623 : Cert ws 64 (⟨⟨134217728,33554432,268435456,33554432⟩,⟨201326592,67108864,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .a leaf1632 leaf1633
theorem joint1624 : Cert ws 64 (⟨⟨134217728,33554432,268435456,0⟩,⟨201326592,67108864,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .d joint1622 joint1623
theorem joint1625 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨201326592,67108864,268435456,67108864⟩⟩ : Region) (List.range 256) := divideCert .b joint1618 joint1624
theorem joint1626 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨201326592,67108864,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d joint1625 leaf1634
theorem joint1627 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨268435456,67108864,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint1626 leaf1635
theorem joint1628 : Cert ws 64 (⟨⟨134217728,67108864,268435456,67108864⟩,⟨201326592,134217728,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b leaf1637 leaf1638
theorem joint1629 : Cert ws 64 (⟨⟨134217728,67108864,268435456,67108864⟩,⟨268435456,134217728,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .a joint1628 leaf1639
theorem joint1630 : Cert ws 64 (⟨⟨134217728,67108864,268435456,0⟩,⟨268435456,134217728,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .d leaf1636 joint1629
theorem joint1631 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨268435456,134217728,268435456,134217728⟩⟩ : Region) (List.range 256) := divideCert .b joint1627 joint1630
theorem joint1632 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨268435456,134217728,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .d joint1631 leaf1640
theorem joint1633 : Cert ws 64 (⟨⟨134217728,0,268435456,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1632 leaf1641
theorem joint1634 : Cert ws 64 (⟨⟨0,0,268435456,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1613 joint1633
theorem joint1635 : Cert ws 64 (⟨⟨0,-268435456,268435456,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1241 joint1634
theorem joint1636 : Cert ws 64 (⟨⟨-268435456,-268435456,268435456,0⟩,⟨268435456,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1235 joint1635
theorem joint1637 : Cert ws 64 (⟨⟨-33554432,100663296,0,268435456⟩,⟨0,134217728,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1648 leaf1649
theorem joint1638 : Cert ws 64 (⟨⟨-33554432,67108864,0,268435456⟩,⟨0,134217728,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1647 joint1637
theorem joint1639 : Cert ws 64 (⟨⟨-33554432,67108864,0,268435456⟩,⟨0,134217728,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1638 leaf1650
theorem joint1640 : Cert ws 64 (⟨⟨-67108864,67108864,0,268435456⟩,⟨0,134217728,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1646 joint1639
theorem joint1641 : Cert ws 64 (⟨⟨-67108864,0,0,268435456⟩,⟨0,134217728,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1645 joint1640
theorem joint1642 : Cert ws 64 (⟨⟨-67108864,0,0,268435456⟩,⟨0,134217728,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1641 leaf1651
theorem joint1643 : Cert ws 64 (⟨⟨-134217728,0,0,268435456⟩,⟨0,134217728,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1644 joint1642
theorem joint1644 : Cert ws 64 (⟨⟨-104857600,255852544,0,268435456⟩,⟨-100663296,260046848,16777216,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1659 leaf1660
theorem joint1645 : Cert ws 64 (⟨⟨-104857600,251658240,0,268435456⟩,⟨-100663296,260046848,16777216,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1658 joint1644
theorem joint1646 : Cert ws 64 (⟨⟨-109051904,251658240,0,268435456⟩,⟨-100663296,260046848,16777216,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1657 joint1645
theorem joint1647 : Cert ws 64 (⟨⟨-109051904,251658240,0,268435456⟩,⟨-100663296,260046848,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1646 leaf1661
theorem joint1648 : Cert ws 64 (⟨⟨-109051904,260046848,0,268435456⟩,⟨-100663296,268435456,16777216,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1662 leaf1663
theorem joint1649 : Cert ws 64 (⟨⟨-104857600,264241152,16777216,268435456⟩,⟨-100663296,268435456,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1666 leaf1667
theorem joint1650 : Cert ws 64 (⟨⟨-104857600,260046848,16777216,268435456⟩,⟨-100663296,268435456,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1665 joint1649
theorem joint1651 : Cert ws 64 (⟨⟨-109051904,260046848,16777216,268435456⟩,⟨-100663296,268435456,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1664 joint1650
theorem joint1652 : Cert ws 64 (⟨⟨-109051904,260046848,0,268435456⟩,⟨-100663296,268435456,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1648 joint1651
theorem joint1653 : Cert ws 64 (⟨⟨-109051904,251658240,0,268435456⟩,⟨-100663296,268435456,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1647 joint1652
theorem joint1654 : Cert ws 64 (⟨⟨-117440512,251658240,0,268435456⟩,⟨-100663296,268435456,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1656 joint1653
theorem joint1655 : Cert ws 64 (⟨⟨-117440512,251658240,0,268435456⟩,⟨-100663296,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1654 leaf1668
theorem joint1656 : Cert ws 64 (⟨⟨-117440512,234881024,0,268435456⟩,⟨-100663296,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1655 joint1655
theorem joint1657 : Cert ws 64 (⟨⟨-134217728,234881024,0,268435456⟩,⟨-100663296,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1654 joint1656
theorem joint1658 : Cert ws 64 (⟨⟨-134217728,234881024,0,268435456⟩,⟨-100663296,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1657 leaf1669
theorem joint1659 : Cert ws 64 (⟨⟨-134217728,201326592,0,268435456⟩,⟨-100663296,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1653 joint1658
theorem joint1660 : Cert ws 64 (⟨⟨-83886080,218103808,0,268435456⟩,⟨-75497472,234881024,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1672 leaf1673
theorem joint1661 : Cert ws 64 (⟨⟨-83886080,218103808,0,268435456⟩,⟨-67108864,234881024,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1660 leaf1674
theorem joint1662 : Cert ws 64 (⟨⟨-83886080,218103808,0,268435456⟩,⟨-67108864,234881024,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1661 leaf1675
theorem joint1663 : Cert ws 64 (⟨⟨-83886080,201326592,0,268435456⟩,⟨-67108864,234881024,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1671 joint1662
end MinkowskiProjective.Bounds.Eight

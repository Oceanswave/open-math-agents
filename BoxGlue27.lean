import BoxCheck413
import BoxCheck435
import BoxCheck436
import BoxCheck437
import BoxCheck438
import BoxCheck439
import BoxCheck440
import BoxCheck441
import BoxCheck442
import BoxCheck443
import BoxCheck444
import BoxCheck445
import BoxCheck446
import BoxCheck447
import BoxCheck448
import BoxCheck449
import BoxCheck450
import BoxCheck451
import BoxGlue25
import BoxGlue26
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem joint1728 : Cert ws 64 (⟨⟨-100663296,201326592,0,268435456⟩,⟨-67108864,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1665 joint1727
theorem joint1729 : Cert ws 64 (⟨⟨-134217728,201326592,0,268435456⟩,⟨-67108864,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1659 joint1728
theorem joint1730 : Cert ws 64 (⟨⟨-134217728,201326592,0,268435456⟩,⟨-67108864,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1729 leaf1740
theorem joint1731 : Cert ws 64 (⟨⟨-134217728,134217728,0,268435456⟩,⟨-67108864,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1652 joint1730
theorem joint1732 : Cert ws 64 (⟨⟨-50331648,134217728,0,268435456⟩,⟨-33554432,167772160,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1742 leaf1743
theorem joint1733 : Cert ws 64 (⟨⟨-67108864,134217728,0,268435456⟩,⟨-33554432,167772160,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1741 joint1732
theorem joint1734 : Cert ws 64 (⟨⟨-67108864,134217728,0,268435456⟩,⟨-33554432,167772160,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1733 leaf1744
theorem joint1735 : Cert ws 64 (⟨⟨-58720256,192937984,0,268435456⟩,⟨-50331648,201326592,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1748 leaf1749
theorem joint1736 : Cert ws 64 (⟨⟨-58720256,184549376,0,268435456⟩,⟨-50331648,201326592,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1747 joint1735
theorem joint1737 : Cert ws 64 (⟨⟨-67108864,184549376,0,268435456⟩,⟨-50331648,201326592,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1746 joint1736
theorem joint1738 : Cert ws 64 (⟨⟨-67108864,184549376,0,268435456⟩,⟨-50331648,201326592,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1737 leaf1750
theorem joint1739 : Cert ws 64 (⟨⟨-67108864,167772160,0,268435456⟩,⟨-50331648,201326592,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1745 joint1738
theorem joint1740 : Cert ws 64 (⟨⟨-50331648,167772160,0,268435456⟩,⟨-33554432,184549376,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1751 leaf1752
theorem joint1741 : Cert ws 64 (⟨⟨-50331648,184549376,0,268435456⟩,⟨-33554432,201326592,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1753 leaf1754
theorem joint1742 : Cert ws 64 (⟨⟨-50331648,167772160,0,268435456⟩,⟨-33554432,201326592,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1740 joint1741
theorem joint1743 : Cert ws 64 (⟨⟨-67108864,167772160,0,268435456⟩,⟨-33554432,201326592,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1739 joint1742
theorem joint1744 : Cert ws 64 (⟨⟨-50331648,167772160,67108864,268435456⟩,⟨-33554432,201326592,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1756 leaf1757
theorem joint1745 : Cert ws 64 (⟨⟨-67108864,167772160,67108864,268435456⟩,⟨-33554432,201326592,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1755 joint1744
theorem joint1746 : Cert ws 64 (⟨⟨-67108864,167772160,0,268435456⟩,⟨-33554432,201326592,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1743 joint1745
theorem joint1747 : Cert ws 64 (⟨⟨-67108864,134217728,0,268435456⟩,⟨-33554432,201326592,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1734 joint1746
theorem joint1748 : Cert ws 64 (⟨⟨-33554432,134217728,0,268435456⟩,⟨-16777216,167772160,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1758 leaf1759
theorem joint1749 : Cert ws 64 (⟨⟨-33554432,134217728,0,268435456⟩,⟨0,167772160,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1748 leaf1760
theorem joint1750 : Cert ws 64 (⟨⟨-33554432,134217728,0,268435456⟩,⟨0,167772160,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1749 leaf1761
theorem joint1751 : Cert ws 64 (⟨⟨-33554432,167772160,0,268435456⟩,⟨0,201326592,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1762 leaf1763
theorem joint1752 : Cert ws 64 (⟨⟨-33554432,134217728,0,268435456⟩,⟨0,201326592,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1750 joint1751
theorem joint1753 : Cert ws 64 (⟨⟨-67108864,134217728,0,268435456⟩,⟨0,201326592,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1747 joint1752
theorem joint1754 : Cert ws 64 (⟨⟨-67108864,134217728,0,268435456⟩,⟨0,201326592,268435456,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1753 leaf1764
theorem joint1755 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨-58720256,218103808,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1765 leaf1766
theorem joint1756 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨-50331648,218103808,33554432,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1755 leaf1767
theorem joint1757 : Cert ws 64 (⟨⟨-58720256,209715200,33554432,268435456⟩,⟨-50331648,218103808,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1770 leaf1771
theorem joint1758 : Cert ws 64 (⟨⟨-58720256,201326592,33554432,268435456⟩,⟨-50331648,218103808,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1769 joint1757
theorem joint1759 : Cert ws 64 (⟨⟨-67108864,201326592,33554432,268435456⟩,⟨-50331648,218103808,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1768 joint1758
theorem joint1760 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨-50331648,218103808,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1756 joint1759
theorem joint1761 : Cert ws 64 (⟨⟨-67108864,218103808,33554432,268435456⟩,⟨-58720256,226492416,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1773 leaf1774
theorem joint1762 : Cert ws 64 (⟨⟨-67108864,226492416,33554432,268435456⟩,⟨-58720256,234881024,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1775 leaf1776
theorem joint1763 : Cert ws 64 (⟨⟨-67108864,218103808,33554432,268435456⟩,⟨-58720256,234881024,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1761 joint1762
theorem joint1764 : Cert ws 64 (⟨⟨-67108864,218103808,33554432,268435456⟩,⟨-50331648,234881024,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1763 leaf1777
theorem joint1765 : Cert ws 64 (⟨⟨-67108864,218103808,0,268435456⟩,⟨-50331648,234881024,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1772 joint1764
theorem joint1766 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨-50331648,234881024,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1760 joint1765
theorem joint1767 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨-33554432,234881024,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1766 leaf1778
theorem joint1768 : Cert ws 64 (⟨⟨-58720256,218103808,67108864,268435456⟩,⟨-50331648,234881024,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1781 leaf1782
theorem joint1769 : Cert ws 64 (⟨⟨-67108864,218103808,67108864,268435456⟩,⟨-50331648,234881024,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1780 joint1768
theorem joint1770 : Cert ws 64 (⟨⟨-67108864,218103808,67108864,268435456⟩,⟨-50331648,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1769 leaf1783
theorem joint1771 : Cert ws 64 (⟨⟨-67108864,201326592,67108864,268435456⟩,⟨-50331648,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1779 joint1770
theorem joint1772 : Cert ws 64 (⟨⟨-50331648,201326592,67108864,268435456⟩,⟨-33554432,218103808,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1784 leaf1785
theorem joint1773 : Cert ws 64 (⟨⟨-50331648,201326592,67108864,268435456⟩,⟨-33554432,218103808,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1772 leaf1786
theorem joint1774 : Cert ws 64 (⟨⟨-50331648,218103808,100663296,268435456⟩,⟨-41943040,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1788 leaf1789
theorem joint1775 : Cert ws 64 (⟨⟨-50331648,218103808,100663296,268435456⟩,⟨-33554432,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1774 leaf1790
theorem joint1776 : Cert ws 64 (⟨⟨-50331648,218103808,67108864,268435456⟩,⟨-33554432,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1787 joint1775
theorem joint1777 : Cert ws 64 (⟨⟨-50331648,201326592,67108864,268435456⟩,⟨-33554432,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1773 joint1776
theorem joint1778 : Cert ws 64 (⟨⟨-67108864,201326592,67108864,268435456⟩,⟨-33554432,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1771 joint1777
theorem joint1779 : Cert ws 64 (⟨⟨-67108864,201326592,0,268435456⟩,⟨-33554432,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1767 joint1778
theorem joint1780 : Cert ws 64 (⟨⟨-67108864,234881024,0,268435456⟩,⟨-50331648,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1791 leaf1792
theorem joint1781 : Cert ws 64 (⟨⟨-67108864,234881024,0,268435456⟩,⟨-33554432,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1780 leaf1793
theorem joint1782 : Cert ws 64 (⟨⟨-67108864,234881024,67108864,268435456⟩,⟨-58720256,243269632,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1794 leaf1795
theorem joint1783 : Cert ws 64 (⟨⟨-67108864,243269632,67108864,268435456⟩,⟨-58720256,251658240,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1796 leaf1797
theorem joint1784 : Cert ws 64 (⟨⟨-67108864,234881024,67108864,268435456⟩,⟨-58720256,251658240,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .b joint1782 joint1783
theorem joint1785 : Cert ws 64 (⟨⟨-67108864,234881024,67108864,268435456⟩,⟨-50331648,251658240,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1784 leaf1798
theorem joint1786 : Cert ws 64 (⟨⟨-58720256,234881024,100663296,268435456⟩,⟨-50331648,251658240,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1800 leaf1801
theorem joint1787 : Cert ws 64 (⟨⟨-67108864,234881024,100663296,268435456⟩,⟨-50331648,251658240,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .a leaf1799 joint1786
theorem joint1788 : Cert ws 64 (⟨⟨-67108864,234881024,67108864,268435456⟩,⟨-50331648,251658240,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c joint1785 joint1787
theorem joint1789 : Cert ws 64 (⟨⟨-67108864,251658240,67108864,268435456⟩,⟨-58720256,268435456,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .b leaf1802 leaf1803
theorem joint1790 : Cert ws 64 (⟨⟨-67108864,251658240,67108864,268435456⟩,⟨-50331648,268435456,100663296,268435456⟩⟩ : Region) (List.range 256) := divideCert .a joint1789 leaf1804
theorem joint1791 : Cert ws 64 (⟨⟨-67108864,260046848,100663296,268435456⟩,⟨-58720256,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := divideCert .c leaf1806 leaf1807
end MinkowskiProjective.Bounds.Eight

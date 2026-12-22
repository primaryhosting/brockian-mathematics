"""Exercise the strict and inclusive endpoints and compare with direct inversion."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy
import unittest

evaluate = runpy.run_path(str(Path(__file__).with_name("compare.py")))["evaluate"]


class Tests(unittest.TestCase):
    def paper(self, d):
        return evaluate([".979",".052",".315"],["4.10e-7","2.36e-5"],
                        ["4.44e-6","7.57e-5","8.94e-10"],".31",d)

    def test_strict_endpoint(self):
        d = F(21841,734928000)
        self.assertTrue(self.paper(d-F(1,10**12))["response_and_gain"]["passes"])
        self.assertEqual(self.paper(d)["response_and_gain"]["failed_tests"],["first_displacement"])
        self.assertTrue(self.paper(d)["spectral_floor"]["passes"])

    def test_inclusive_endpoint(self):
        d = F(641,778000)
        self.assertTrue(self.paper(d)["spectral_floor"]["passes"])
        self.assertFalse(self.paper(d+F(1,10**12))["spectral_floor"]["passes"])

    def test_nominal_failure(self):
        r = evaluate([1,2,1],[0,0],[1,1,1],0,0)
        self.assertEqual(r["response_and_gain"]["admissible"],"empty")
        self.assertEqual(r["spectral_floor"]["admissible"],"empty")

    def test_bad_domain(self):
        for matrix in ([1,-1,1],[0,0,2]):
            with self.assertRaises(ValueError):
                evaluate(matrix,[1,1],[1,1,2],0,0)

    def test_against_direct_corner_solutions(self):
        # Small rational grid including equality, ties and zero force.
        for a,b,c,j,k,d in product([2,4],[0,1],[2,3],[0,1,3],[0,1,2],[F(0),F(1,4),F(1,2)]):
            result = evaluate([a,b,c],[j,k],[1,1,2],1,d)
            good = floor = True
            for i,l,m in product([-1,1],repeat=3):
                A,B,C = a+i*d,b+l*d,c+m*d
                floor &= A>=1 and C>=1 and (A-1)*(C-1)>=B*B
                D = A*C-B*B
                if D<=0:
                    good = False
                    continue
                if B>=0:
                    x,y = (C*j+B*k)/D,(B*j+A*k)/D
                    good &= x<1 and y<1 and j*x+k*y<4
            self.assertEqual(good,result["response_and_gain"]["passes"])
            self.assertEqual(floor,result["spectral_floor"]["passes"])


if __name__=="__main__":
    unittest.main()

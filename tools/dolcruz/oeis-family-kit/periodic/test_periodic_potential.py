#!/usr/bin/env python3
"""Mathematical and rejection checks for the reusable periodic-graph generator."""
import unittest
from periodic_potential import analyze,offsets,pack,unpack,validate

class PeriodicPotentialTests(unittest.TestCase):
    def setUp(self):
        self.square={'classes':1,'root':[0,0,0],
          'edges':[[0,0,1,0],[0,0,-1,0],[0,0,0,1],[0,0,0,-1]],
          'gradients':[[1,1],[1,-1],[-1,1],[-1,-1]]}
    def test_square_grid_manhattan_spheres(self):
        r=analyze(self.square,12)
        self.assertEqual(r['shells'],[1]+[4*n for n in range(1,13)])
        self.assertEqual(r['sample_mismatch_count'],0)
        self.assertFalse(r['may_submit'])
    def test_invalid_steeper_gradient_rejected(self):
        self.square['gradients']=[[2,0]]
        with self.assertRaisesRegex(ValueError,'negative cycle'):offsets(self.square)
    def test_missing_reverse_edge_rejected(self):
        self.square['edges'].pop()
        with self.assertRaisesRegex(ValueError,'undirected'):validate(self.square)
    def test_disconnected_quotient_rejected(self):
        self.square['classes']=2
        with self.assertRaisesRegex(ValueError,'disconnected'):offsets(self.square)
    def test_noninteger_gradient_rejected(self):
        self.square['gradients']=[[0.5,0]]
        with self.assertRaisesRegex(ValueError,'integer pairs'):validate(self.square)
    def test_truncated_edge_rejected(self):
        self.square['edges']=[[0]]
        with self.assertRaisesRegex(ValueError,'invalid edge'):validate(self.square)
    def test_packed_boundary_and_overflow(self):
        v=[-8,-7,0,1,7]
        self.assertEqual(unpack(pack(v,4,8),4,len(v),8),v)
        with self.assertRaises(ValueError):pack([-9],4,8)
        with self.assertRaises(ValueError):pack([8],4,8)

if __name__=='__main__':unittest.main()

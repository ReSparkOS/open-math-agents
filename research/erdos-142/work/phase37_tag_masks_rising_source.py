"""Regenerate the rising-seam frame from its previously checked flat-tag version."""
from pathlib import Path

root=Path(__file__).resolve().parents[1]/'outputs'
text=(root/'TiltedSeamFrame.lean').read_text(encoding='utf-8')
text=text.replace('TiltedSeamFrame','RisingSeamFrame')
text=text.replace('A seam patch with a position-dependent third tag.',
                  'A tilted seam patch with a rising boundary for its third tag.')
text=text.replace('def Base (w : Pt)', '''def b : ℝ := 4321967500001358019/5432076000000000000
def c : ℝ := 293/457
def t : ℝ := 5/37

def Base (w : Pt)''')
text=text.replace('2*w.1+w.2<79/50','2*w.1+w.2<2*b')
text=text.replace('w.2<(1+w.1-129/100)/25','w.2<t*(1+w.1-2*c)')
text=text.replace('29/50<w.1','4*b-2<2*w.1+w.2')
text=text.replace('29/50<(raw p 0 1).1','4*b-2<2*(raw p 0 1).1+(raw p 0 1).2')
text=text.replace('(p.1-129/200)/25','t*(p.1-c)')
text=text.replace('w.1<79/100','w.1<b').replace('w.2<1/50','w.2<1/15')
text=text.replace('  exact ⟨⟨x,by linarith⟩,y,by linarith⟩',
                  '  norm_num [b,c,t] at *\n  exact ⟨⟨x,by linarith⟩,y,by linarith⟩')
text=text.replace('  unfold unitOpen\n','  unfold unitOpen\n  dsimp [b] at *\n')
text=text.replace('  have ub := base_box hu\n  have mb := base_box hm\n  have wb := base_box hw\n','')
(root/'RisingSeamFrame.lean').write_text(text,encoding='utf-8')

text=(root/'TiltedSeamReturn.lean').read_text(encoding='utf-8').replace(
    'TiltedSeamFrame','RisingSeamFrame')
text=text.replace('p.2<1/50 → 11/20<p.1','p.2<1/15 → 11/10<2*p.1+p.2')
text=text.replace('p.2<13/25','p.2<17/30')
text=text.replace('⟨x,s,S,_⟩','⟨x,s,S,slant⟩')
text=text.replace('  obtain ⟨px,pX,py,pY⟩ := pu', '''  have mtop := hm.2.1
  dsimp [b] at ex eX mx mX mtop
  obtain ⟨px,pX,py,pY⟩ := pu''')
text=text.replace('norm_num [lift] at rx ry','norm_num [lift] at rx ry')
text=text.replace('p.2<1/50','p.2<1/15')
text=text.replace('[bot low,rx,mX,ex]','[bot low,rx,ry,mtop,ex,ey]')
text=text.replace('| linarith only [rx,b,B,px,pX,mx,mX,ex,eX,tagx]',
                  '| dsimp [RisingSeamFrame.b] at tagx\n              linarith only [rx,b,B,ng,mtop,tagx]')
(root/'RisingSeamReturn.lean').write_text(text,encoding='utf-8')

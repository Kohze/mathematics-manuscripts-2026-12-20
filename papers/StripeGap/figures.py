"""Generate the manuscript's vector figures with ReportLab. No external assets."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as col
import math
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from matplotlib import get_data_path
from pathlib import Path
for f in ['DejaVuSans','DejaVuSans-Bold','DejaVuSans-Oblique']:
    pdfmetrics.registerFont(TTFont(f,str(Path(get_data_path())/'fonts'/'ttf'/(f+'.ttf'))))
ink='#172F42';teal='#006B68';amber='#A34720'; light='#CCD6D8'
def new(name,h):
    global c
    c=canvas.Canvas(name+'.pdf',pagesize=(450,h),invariant=True,initialFontName='DejaVuSans')
    c.setTitle(name)
def label(x,y,t,z=9,color=ink,font='DejaVuSans-Bold'):
    c.setFillColor(col(color));c.setFont(font,z);c.drawCentredString(x,y,t)
def line(a,b,x,y,color=light,w=.6):
    c.setStrokeColor(col(color));c.setLineWidth(w);c.line(a,b,x,y)
def dot(x,y,i):
    c.setFillColor(col([light,teal,amber][i]))
    if i==2:c.rect(x-3.1,y-3.1,6.2,6.2,stroke=0,fill=1)
    else:c.circle(x,y,3.35 if i else 1.65,stroke=0,fill=1)
new('stripes',120)
for k,(x,t) in enumerate([(75,'Type 1'),(225,'Type 2'),(375,'Incompatible')]):
    label(x,108,t,10)
    for i in range(7):
        line(x+15*(i-3),26,x+15*(i-3),86,'#DEE5E7')
    for j in range(5):line(x-45,26+15*j,x+45,26+15*j,'#DEE5E7')
    a=[[1,4,5],[],[3]][k];b=[[],[1,3],[2]][k]
    for i in a:line(x+15*(i-3),19,x+15*(i-3),93,teal,1.3)
    for j in b:line(x-52,26+15*j,x+52,26+15*j,amber,1.3)
    for i in range(7):
        for j in range(5):dot(x+(i-3)*15,26+j*15,1 if i in a else 2 if j in b else 0)
    if k==2:
        c.setFillColor(col('#FFFFFF'));c.setStrokeColor(col(ink));c.setLineWidth(1)
        c.circle(x,56,6.5,stroke=1,fill=1)
        for t in (1,-1):line(x-3,56+3*t,x+3,56-3*t,ink,1.4)
    label(x,4,['Three columns','Two rows','One site forced twice'][k],9,ink,'DejaVuSans')
c.save()
new('limits',145)
xmin,xmax=40,433
def X(x):return xmin+(xmax-xmin)*x/1.6
def Y(y):return 22+106*y
for y in [0,.5,1]:
    line(xmin,Y(y),xmax,Y(y))
    label(26,Y(y)-3,str(y),8,ink,'DejaVuSans')
for x in [0,.25,.5,.75,1,1.25,1.5]:
    line(X(x),Y(0)-3,X(x),Y(0),ink)
    label(X(x),8,'%g'%x,8,ink,'DejaVuSans')
c.setDash(2.5,2.5);line(X(1),22,X(1),131,'#8C999D');c.setDash()
for n,color in [(4,amber),(16,'#5478A3'),(0,teal)]:
    path=c.beginPath()
    for i in range(321):
        x=i/200
        y=max(0,1-x) if not n else math.log2(1+(2**n-1)*2**(-n*x))/n
        (path.lineTo if i else path.moveTo)(X(x),Y(y))
    c.setStrokeColor(col(color));c.setLineWidth(1.7 if not n else 1.25);c.drawPath(path,stroke=1,fill=0)
for i,(t,color) in enumerate([('L = 4',amber),('L = 16','#5478A3'),('Limit',teal)]):
    x=222+71*i;line(x,119,x+15,119,color,1.6);label(x+36,116,t,8.5,color)
label(122,136,'Normalized log trace per site',8.5,ink,'DejaVuSans')
label(432,8,'s / L',8,ink,'DejaVuSans-Oblique')
c.save()

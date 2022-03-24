int main(double* x, int len) {
    double s = 0.;
    int i;
    for (i = 0; i < len; i++) s += x[i]*x[i];
    return s;
}

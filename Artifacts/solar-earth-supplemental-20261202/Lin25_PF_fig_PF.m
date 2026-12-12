close all; clear;


addpath('~ldong/mcode/color_brewer/'); %colormap(brewermap([],'YlGnBu'))
dash_dir = '/glade/work/ldong/DASH/Lin25_PF/';
plt_dir = dash_dir;
        ncfn = 'PF_fig_PF.nc';
        % varnames = {'iR0', 'MLTi', 'twin', 'flb', 'fub', 'xiplt', 'yiplt', 'S_par_plt', 'jmax', 'kmax', ...
        %        'TPOYN', 'spacols', 'bpscols', 'fltcols', 'fltrxys', 'fltraces', 'xe', 'ye', 'ErspcI', 'PFp_clines_eq', 'xyzeq_peak', ...
        %        'tplt', 'dsfl', 'emrd_plts', 'bphi_plts'};
        ncname = [dash_dir,ncfn]; disp(ncname);
        ncid = netcdf.open(ncname,'NC_NOWRITE'); 
        info = ncinfo(ncname);
        varnames = {}; % store all available variable names.
        for ii=1:size(info.Variables,2)
            varnames{ii} = info.Variables(ii).Name;
            disp([num2str(ii,'%02d'),' ',info.Variables(ii).Name]); 
        end

        for ii=1:length(varnames)
            varid = netcdf.inqVarID(ncid,varnames{ii});   
            eval([varnames{ii},' = netcdf.getVar(ncid,varid);']);
        end
        netcdf.close(ncid);

        %%
        spacols = {};
        bpscols = {};
        fltcols = {};
        fltrxys = {};
        for ii=1:156
            spacols{ii} = eval(['spacols_',num2str(ii,'%06d')]);
            bpscols{ii} = eval(['bpscols_',num2str(ii,'%06d')]);
            fltcols{ii} = eval(['fltcols_',num2str(ii,'%06d')]);
            fltrxys{ii} = eval(['fltrxys_',num2str(ii,'%06d')]);
        end

        PFp_clines_eq = {};
        for ii=1:2
            PFp_clines_eq{ii} = eval(['PFp_clines_eq_',num2str(ii,'%06d')]);
        end

        %%

    r_flt = sqrt(sum(fltraces.^2,2));
    mlat_flt = asin(fltraces(:,3)./r_flt)*180/pi;
    [~,ieq_flt] = min(abs(mlat_flt));
    req_flt = r_flt(ieq_flt); % find the radial location where the peak field line pierces the eq plane.

%    MLTi = round(MLT_peak);
    str_pos = ['MLT=',num2str(MLTi,'%.1f'),', L=',num2str(req_flt,'%.1f')];
    % MLTi = 7; % default to choose the MLT with peak S// at remix alt.
    th0 = MLTi*15-180;
    lat0 = 0; % try off-equatorial plane.
    r0s = req_flt; % [-1,0,1]+req_flt
    x0s = r0s.*cosd(th0).*cosd(lat0);
    y0s = r0s.*sind(th0).*cosd(lat0);
    z0s = r0s.*sind(lat0);
    npts = length(r0s);

cl_blu = [0.0000 0.4470 0.7410]; %	'#0072BD'	
cl_ora = [0.8500 0.3250 0.0980]; %	'#D95319'	
cl_yel = [0.9290 0.6940 0.1250]; %	'#EDB120'	
cl_pur = [0.4940 0.1840 0.5560]; %	'#7E2F8E'	
cl_gre = [0.4660 0.6740 0.1880]; %	'#77AC30'	
cl_sky = [0.3010 0.7450 0.9330]; %	'#4DBEEE'	
cl_red = [0.6350 0.0780 0.1840]; %	'#A2142F'	

panlabs = {'(a)','(b)','(c)','(d)','(e)','(f)','(g)',...
    '(h)','(i)','(j)','(k)','(l)','(m)','(n)',...
    '(o)','(p)','(q)','(r)','(s)','(t)',...
    '(u)','(v)','(w)','(x)','(y)','(z)'};

str_fbd = [num2str(flb,'%.1f'),' - ',num2str(fub,'%.1f'),' mHz'];
    %% Figure 1 for the Poynting flux paper.
    % 3x2: 1. remix PF; 2. MD plane S//. 3. eq plane Er; 4. MD plane Bphi;
    % 5. field-aligned keogram of Emrd; 6. field-aligned keogram of Bphi.
    % var1: S_par_mix
%    xiplt = xISP;
%    yiplt = yISP;
%    S_par_plt = S_par_mix;
%    cttl_spai = {['5-',num2str(twin,'%d'),'s'], 'S_{A//} [mW/m^2]'};
    cttl_spai = {'$\langle S_{A//}\rangle$ $[mW/m^2]$'};
    [~,imax] = max(S_par_plt(:)); % find peak Spar.
    [jmax,kmax] = ind2sub(size(S_par_plt),imax);
    con_lvl = 0.1;
    llb = 45;
    lats = flip(90:-10:llb);
    spalim = [-1,1]*2.5;
    Xlimi=[-1,1]*cosd(llb);
    Ylimi = Xlimi;
    xt1 = -0.9; xt2 = xt1; xt3 = xt1;
    yt1 = -0.75; yt2 = -0.85; yt3 = -0.95;
    xp1 = -0.8; yp1 = 0.7;
    cl_con = cl_pur;
    cl_max = cl_gre;
    cl_lat = 'r';
    cl_pa1 = 'k';
    cmapI = '*RdBu';
    az = 0;
    % var2: spacols, fltcols
    spamlim = [-1,1]*0.05;
    Xlim = [-1,1]*15;
    Zlim = Xlim;
%    cttl_spam = {['5-',num2str(twin,'%d'),'s'], 'S_{//} [mW/m^2]'};
    ttl_mlt = ['MLT = ',num2str(MLTi,'%.0f')];
    xt12 = -13; yt12 = 13;
    xt22 = -40; yt22 = -30;
    msize = 8;
    % var3: ErspcI, xe, ye
    Erspclim = [0,5];
    cmapM = '*RdYlBu';
    Ylim = Xlim;
    cttl_Erspc = {str_fbd,'RIP E_r [mV/m]'}; %,{str_fbd,'RIP E_\phi [mV/m]'},{str_fbd,'RIP B_z [nT]'}
    xp2 = -14; yp2 = 13;
    cl_pa2 = 'w';
    % var4: bpscols, fltcols
    bpsmlim = [0,15];
    fstr = [num2str(flb,'%.1f'),'-',num2str(fub,'%.1f'),' mHz'];
    cttl_bphi = {fstr,'RIP B_\phi [nT]'};

        keo_plts = {emrd_plts, bphi_plts};
        keo_cttls = {'$E_{mrd}$ [mV/m]','$B_{\phi}$ [nT]'};
        str_bscl = '';

    emrdlim = [-1,1]*max(abs(keo_plts{1}(:))); %emrdlim = [-1,1]*Erspclim(2);
    bphilim = [-1,1]*max(abs(keo_plts{2}(:))); %bphilim = [-1,1]*bpsmlim(2);
    keo_lims = {emrdlim,bphilim};
    slim = [-1,1]*(max(dsfl)*1.03);
%    tplt = (UT_fls-UT_fls(1))*60; %UT_fls/1440;

    tlim = [0,600];
    ttick = 0:100:600;
    % tlim = [smin1,emin1]/1440;
    % ttick = (smin1:100/60:emin1)/1440;
    
    xp3 = 50; % s
    yp3 = 8; % RE
    str_pfl = {'Keogram along the','Peak Field Line:',['MLT=',num2str(MLTi,'%.0f'),', L=',num2str(r0s,'%.1f')]};

    lwid = 2; font = 14;
    hps = {}; cls = {};
    pngname = [plt_dir,'PF_Poynting_FLR_iR0',num2str(iR0,'%03d'),'_MLT',num2str(round(MLTi*100),'%04d'),'_twin',num2str(twin,'%05d'),...
        '_',num2str(flb*10,'%4.0f'),'mHz_',num2str(fub*10,'%4.0f'),'mHz',str_bscl];
    disp(['Plotting ',pngname]);
    nrow =3; ncol = 2; fpos = [1,10,900,900];
    fig = figure('position',fpos,'visible','on');

    isub = 1; % 1. remix PF;
    hps{isub} = subplot(nrow,ncol,isub);
    hold on; box on; axis equal tight off; view(az,90);
    set(gca,'LineWidth',lwid,'Fontsize',font);
    colormap(gca,brewermap([],cmapI));
    pcolor(xiplt,yiplt,S_par_plt); % *Spar_max/max(S_par_plt(:))
    contour(xiplt,yiplt,S_par_plt,[1,1]*con_lvl,'color',cl_con,'LineWidth',lwid,'showtext','off');
    plot(xiplt(jmax,kmax),yiplt(jmax,kmax),'x','color',cl_max,'LineWidth',lwid*2,'Markersize',8);
    plotion1(cl_lat,lats);
    shading interp;
    cls{isub} = colorbar;
    clim(spalim);
    xlim(Xlimi);
    ylim(Ylimi);
    ylabel(cls{isub},cttl_spai,'Interpreter','latex');
    title('Average Alfvenic Poynting Flux');
    text(xt1,yt1,['Total: ',num2str(TPOYN,'%.1f'),' GW'],'Fontsize',font-2,'FontWeight','Bold');
    text(xt2,yt2,['Peak: ',num2str(max(S_par_plt(:)),'%.1f'),' mW/m^2'],'Fontsize',font-2,'FontWeight','Bold','color',cl_max);
    text(xt3,yt3,['Contour: ',num2str(con_lvl,'%.1f'),' mW/m^2'],'Fontsize',font-2,'FontWeight','Bold','color',cl_con);
    text(xp1,yp1,panlabs{isub},'Fontsize',font-2,'FontWeight','Bold','color',cl_pa1);

    isub = 2; % 2. MD plane S//.
    hps{isub} = subplot(nrow,ncol,isub); 
    hold on; box on; grid on; axis equal tight; warning off;
    set(gca,'LineWidth',lwid,'Fontsize',font);
    colormap(gca,brewermap([],cmapI));
    varcoli = spacols;
    for jj=1:length(fltcols)
        % get all sampled field lines at this longitude. Here the 3 means there are three longitudes.
        flt = fltcols{jj}; 
        fltxy = fltrxys{jj};
        surf(repmat(fltxy',2,1),repmat(flt(:,3)',2,1),zeros(2,length(fltxy)),repmat(varcoli{jj}',2,1),'EdgeColor','interp','LineWidth',2);
    end
    % Plot the field line threading peak S//.
    plot(sqrt(fltraces(:,1).^2+fltraces(:,2).^2),fltraces(:,3),'color',1-cl_con,'LineWidth',lwid);
    for ii=1:npts
        plot(r0s(ii)*cosd(lat0),r0s(ii)*sind(lat0),'x','LineWidth',lwid,'Markersize',msize-2,'color',cl_max);
    end
    view(2); 
    cls{isub} = colorbar; 
    clim(spamlim);
    xlim(Xlim); 
    ylim(Zlim);
    xlabel('R_{XY} [R_E]');
    ylabel('Z [R_E]');
    ylabel(cls{isub},cttl_spai,'Interpreter','latex');
    set(cls{isub},'ytick',[-1,0,1]*spamlim(2));
    title(ttl_mlt);
    % text(xt22,yt22,str_pfl,'Fontsize',font-2,'FontWeight','Bold','color',cl_max);
    text(xt12,yt12,panlabs{isub},'Fontsize',font-2,'FontWeight','Bold','color',cl_pa1);

    isub = 3; % 3. eq plane Er;
    hps{isub} = subplot(nrow,ncol,isub);
    hold on; box on; grid on; axis equal tight;
    set(gca,'LineWidth',lwid,'Fontsize',font);
    colormap(gca,brewermap([],cmapM));
    pcolor(xe,ye,ErspcI); 
    shading interp; 
    cls{isub} = colorbar; 
    clim(Erspclim);
    for ii=1:length(PFp_clines_eq)
        temp = PFp_clines_eq{ii};
        plot(temp(1,:),temp(2,:),'color',cl_con,'LineWidth',lwid);
    end
    plot(xyzeq_peak(1),xyzeq_peak(2),'x','color',cl_max,'LineWidth',lwid*2,'Markersize',8);
    xlim(Xlim);
    ylim(Ylim);
    xlabel('X [R_E]');
    ylabel('Y [R_E]');
    ylabel(cls{isub},cttl_Erspc);
    text(xp2,yp2,panlabs{isub},'Fontsize',font-2,'FontWeight','Bold','color',cl_pa2);

    isub = 4; % 4. MD plane Bphi;
    hps{isub} = subplot(nrow,ncol,isub); 
    hold on; box on; grid on; axis equal tight; warning off;
    set(gca,'LineWidth',lwid,'Fontsize',font);
    colormap(gca,brewermap([],cmapM));
    varcoli = bpscols;
    for jj=1:length(fltcols)
        % get all sampled field lines at this longitude. Here the 3 means there are three longitudes.
        flt = fltcols{jj}; 
        fltxy = fltrxys{jj};
        surf(repmat(fltxy',2,1),repmat(flt(:,3)',2,1),zeros(2,length(fltxy)),repmat(varcoli{jj}',2,1),'EdgeColor','interp','LineWidth',2);
    end
    % Plot the field line threading peak S//.
    plot(sqrt(fltraces(:,1).^2+fltraces(:,2).^2),fltraces(:,3),'color',1-cl_con,'LineWidth',lwid);
    % Plot location of peak S//.
    % plot(sqrt(xyzeq_peak(1).^2+xyzeq_peak(2).^2),xyzeq_peak(3),'x','color',cl_max,'LineWidth',lwid,'Markersize',msize);
    for ii=1:npts
        plot(r0s(ii)*cosd(lat0),r0s(ii)*sind(lat0),'x','LineWidth',lwid,'Markersize',msize-2,'color',cl_max);
    end
    view(2); 
    cls{isub} = colorbar; 
    clim(bpsmlim);
    xlim(Xlim); 
    ylim(Zlim);
    xlabel('R_{XY} [R_E]');
    ylabel('Z [R_E]');
    ylabel(cls{isub},cttl_bphi);
    % set(cls{isub},'ytick',[-1,0,1]*spamlim(2));
    % title(ttl_mlt);
    text(xt12,yt12,panlabs{isub},'Fontsize',font-2,'FontWeight','Bold','color',cl_pa1);

    for isub = 5:6 % 5/6. field-aligned keogram of Emrd/Bphi;
        ikeo = isub-4;
        hps{isub} = subplot(nrow,ncol,isub); 
        hold on; box on; grid on; axis tight;
        set(gca,'LineWidth',lwid,'Fontsize',font);
        colormap(gca,brewermap([],cmapI));
        pcolor(tplt,dsfl,keo_plts{ikeo});
        shading flat; 
        cls{isub} = colorbar; 
        clim(keo_lims{ikeo});
        ylabel(cls{isub},keo_cttls{ikeo}, 'Interpreter', 'latex');
        xlim(tlim);
        set(gca,'xtick',ttick);
        % datetick('x','MM:ss','keepticks')
        xlabel('Time [seconds]');
        ylim(slim);
        ylabel('s [R_E]');
        if isub==5
            ht = title(str_pfl,'color',cl_max,'Fontsize',font);
        end
        text(xp3,yp3,panlabs{isub},'Fontsize',font-2,'FontWeight','Bold','color',cl_pa1);
    end
    tpos = get(ht,'position');
    set(ht,'position',tpos+[600,0,0]);
    for isub=5:6
        hpos = get(hps{isub},'position');
        set(hps{isub},'position',hpos+[0,0,-0.01,0]);
        cpos = get(cls{isub},'position');
        set(cls{isub},'position',cpos+[-0.02,0,-0.0061,0]);
    end

    print(fig,pngname,'-dpng');
%   close(fig);
